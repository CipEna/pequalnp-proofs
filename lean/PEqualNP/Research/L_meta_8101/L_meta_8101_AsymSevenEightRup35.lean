import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup34

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16209 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 63 ∨ v 429 ∨ v 26 ∨ v 276 ∨ ¬ v 25 ∨ ¬ v 7 ∨ v 398 ∨ v 375 ∨ v 508 ∨ v 494 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 293 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u9x0 (d16207 v h) (neg2 b21) (neg2 b63) (neg2 b275) b508 (neg2 b414) (neg2 b329) b507 (neg2 b18)
  have b2 : ¬ v 2 := u19x0 (d16208 v h) (neg2 b21) b241 b26 (neg2 b7) b398 b375 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b583 b507 (neg2 b379) b373 b59 (neg2 b376) (neg2 b18)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b347 : ¬ v 347 := u11x0 (d15697 v h) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d16211 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 21 ∨ v 26 ∨ v 323 ∨ v 508 ∨ ¬ v 335 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 293 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b2 : ¬ v 2 := u19x0 (d16208 v h) (neg2 b21) b241 b26 (neg2 b7) b398 b375 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b583 b507 (neg2 b379) b373 b59 (neg2 b376) (neg2 b18)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16212 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 21 ∨ v 26 ∨ v 323 ∨ v 508 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 293 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b241 : v 241 := u19x2 (d16208 v h) (neg2 b2) (neg2 b21) b26 (neg2 b7) b398 b375 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b583 b507 (neg2 b379) b373 b59 (neg2 b376) (neg2 b18)
  exact u3x3 h.g13.c1168 (neg2 b241) (neg2 b58) b9

theorem d16213 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 9 ∨ ¬ v 42 ∨ v 508 ∨ ¬ v 335 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16214 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 26 ∨ v 323 ∨ v 508 ∨ ¬ v 335 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u13x0 (d16211 v h) (neg2 b21) b26 b323 b508 (neg2 b335) b486 (neg2 b414) (neg2 b329) (neg2 b293) (neg2 b68) (neg2 b376) (neg2 b18)
  have b2 : ¬ v 2 := u13x0 (d16212 v h) (neg2 b21) b26 b323 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b59 (neg2 b58) (neg2 b376) (neg2 b18)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b509 : v 509 := u8x0 (d16213 v h) (neg2 b9) (neg2 b42) b508 (neg2 b335) (neg2 b414) (neg2 b329) (neg2 b68)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d16216 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 63 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 21 ∨ v 398 ∨ ¬ v 6 ∨ v 522 ∨ v 390 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : ¬ v 45 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d16217 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 26 ∨ v 323 ∨ v 508 ∨ ¬ v 335 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b63 : ¬ v 63 := u9x2 (d16207 v h) b33 (neg2 b21) (neg2 b275) b508 (neg2 b414) (neg2 b329) b507 (neg2 b18)
  have b2 : ¬ v 2 := u11x0 (d16216 v h) b63 (neg2 b10) (neg2 b34) (neg2 b21) b398 (neg2 b6) b522 b390 (neg2 b68) (neg2 b18)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b9 : ¬ v 9 := u8x1 (d16213 v h) b509 (neg2 b42) b508 (neg2 b335) (neg2 b414) (neg2 b329) (neg2 b68)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16218 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 275 ∨ ¬ v 7 ∨ v 375 ∨ v 508 ∨ v 20 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ v 373 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b29 : v 29 := u8x7 (d5616 v h) (neg2 b477) b20 b21 b444 b507 b443 b508
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d16219 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 508 ∨ v 20 ∨ v 486 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : v 21 := u14x0 (d16218 v h) (neg2 b275) (neg2 b7) b375 b508 b20 (neg2 b52) b444 (neg2 b477) b507 (neg2 b379) b443 b373 b60
  have b26 : v 26 := u13x1 (d16214 v h) (neg2 b21) b323 b508 (neg2 b335) b486 (neg2 b414) (neg2 b329) (neg2 b52) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  exact u11x11 (d16217 v h) (neg2 b21) (neg2 b26) b323 b508 (neg2 b335) (neg2 b414) (neg2 b329) (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18)

theorem d16220 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 578 ∨ v 550 ∨ v 20 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  exact u8x8 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378) b20

theorem d16221 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 329 ∨ v 341 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b62 : ¬ v 62 := u6x0 (d16220 v h) b578 b550 b20 (neg2 b293) (neg2 b378)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b21 : ¬ v 21 := u12x0 (d16152 v h) b62 (neg2 b3) b508 b26 b444 b20 (neg2 b17) (neg2 b58) b60 (neg2 b18) b476
  have b25 : v 25 := u7x1 (d16176 v h) b62 b26 (neg2 b17) b341 (neg2 b376) (neg2 b18)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b29 : v 29 := u8x7 (d5616 v h) (neg2 b477) b20 b21 b444 b507 b443 b508
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b375 : ¬ v 375 := u5x0 (d8910 v h) (neg2 b335) (neg2 b329) (neg2 b42) (neg2 b43)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d16222 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b20 : ¬ v 20 := u8x0 (d16200 v h) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b508 : ¬ v 508 := u8x0 (d16206 v h) b8 b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b323 : v 323 := u12x0 (d16219 v h) b508 b20 b486 (neg2 b414) (neg2 b329) (neg2 b52) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b62 : ¬ v 62 := u6x0 (d16220 v h) b578 b550 b20 (neg2 b293) (neg2 b378)
  have b26 : v 26 := u15x0 (d16221 v h) (neg2 b3) (neg2 b17) b508 (neg2 b6) b20 (neg2 b329) b341 (neg2 b52) b444 (neg2 b477) (neg2 b58) b60 (neg2 b18) b476
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  exact u5x5 (d9956 v h) b62 (neg2 b377) b490 b27 b489

theorem d16223 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 49 ∨ v 546 ∨ ¬ v 17 ∨ ¬ v 414 ∨ v 576 ∨ v 548 ∨ v 2 ∨ ¬ v 20 ∨ ¬ v 275 ∨ ¬ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b287 : ¬ v 287 := u9x0 (d10629 v h) b576 b575 b550 b578 b19 (neg2 b75) b548 b547
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b497 : ¬ v 497 := u2x0 h.g28.c2499 (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b54 : v 54 := u7x0 (d4783 v h) (neg2 b17) b497 b465 (neg2 b25) (neg2 b64) (neg2 b380)
  exact u4x4 h.g5.c481 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

theorem d16224 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 323 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b17 : v 17 := u11x1 (d16166 v h) b323 (neg2 b508) (neg2 b20) (neg2 b414) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b445 : v 445 := u16x0 (d16223 v h) (neg2 b49) b546 (neg2 b17) (neg2 b414) b576 b548 b2 (neg2 b20) (neg2 b275) (neg2 b508) (neg2 b8) b444 (neg2 b477) (neg2 b68) b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16225 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 28 ∨ ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 494 ∨ v 445 ∨ v 406 ∨ ¬ v 63 ∨ v 444 ∨ ¬ v 293 ∨ v 579 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 381 ∨ v 59 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d16226 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 94 ∨ v 20 ∨ ¬ v 374 ∨ v 406 ∨ ¬ v 63 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b21 : ¬ v 21 := u17x0 (d16225 v h) b28 (neg2 b2) (neg2 b26) (neg2 b94) b494 b445 b406 (neg2 b63) b444 (neg2 b293) b579 (neg2 b379) b443 (neg2 b381) b59 (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b19 : v 19 := u8x7 (d5860 v h) (neg2 b293) b20 (neg2 b86) b548 b444 b547 b443
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  exact u4x4 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26) (neg2 b30)

theorem d16227 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 279 ∨ ¬ v 21 ∨ v 62 ∨ ¬ v 86 ∨ v 243 ∨ v 494 ∨ v 20 ∨ ¬ v 25 ∨ ¬ v 275 ∨ v 398 ∨ ¬ v 63 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b17 : ¬ v 17 := u9x6 (d13502 v h) (neg2 b29) b444 b62 b443 (neg2 b21) b20 (neg2 b18) (neg2 b376)
  have b277 : v 277 := u7x3 (d10009 v h) b17 (neg2 b86) b280 b276 b279 (neg2 b275)
  exact u3x3 h.g15.c1306 (neg2 b277) (neg2 b58) b1

theorem d16228 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b20 : ¬ v 20 := u9x0 (d16224 v h) b323 (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u13x0 (d16226 v h) (neg2 b86) b243 (neg2 b94) b20 (neg2 b374) b406 (neg2 b63) (neg2 b8) b444 (neg2 b477) (neg2 b68) (neg2 b18)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b548 : v 548 := u8x0 (d16203 v h) (neg2 b86) b20 (neg2 b414) b444 (neg2 b293) b547 b443
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b45 : v 45 := u16x0 (d16227 v h) b279 (neg2 b21) b62 (neg2 b86) b243 b494 b20 (neg2 b25) (neg2 b275) b398 (neg2 b63) b444 (neg2 b68) (neg2 b376) (neg2 b18)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  exact u17x17 (d16225 v h) (neg2 b21) b28 (neg2 b2) (neg2 b26) (neg2 b94) b494 b445 b406 (neg2 b63) b444 (neg2 b293) b579 (neg2 b379) b443 (neg2 b381) b59 (neg2 b18)

theorem d16229 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 580 ∨ v 28 ∨ ¬ v 26 ∨ ¬ v 323 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b207 : ¬ v 207 := u6x3 (d10352 v h) b445 b443 b444 (neg2 b477) (neg2 b172)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16233 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 413 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b323 : v 323 := u8x0 (d16228 v h) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b580 : v 580 := u11x1 (d16229 v h) b445 b28 (neg2 b26) (neg2 b323) (neg2 b508) b444 (neg2 b477) (neg2 b68) (neg2 b18) b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b207 : ¬ v 207 := u6x3 (d10352 v h) b445 b443 b444 (neg2 b477) (neg2 b172)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b7 : ¬ v 7 := u11x3 (d16135 v h) (neg2 b172) b397 b389 (neg2 b281) b546 (neg2 b63) b136 b4 (neg2 b8) (neg2 b68)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b295 : ¬ v 295 := u3x0 h.g16.c1441 (neg2 b58) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b298 : v 298 := u6x1 (d10028 v h) b89 b295 (neg2 b293) b297 b294
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b36 : v 36 := u3x2 h.g17.c1466 (neg2 b298) (neg2 b102)
  exact u4x4 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d16234 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 287 ∨ v 576 ∨ v 548 ∨ ¬ v 323 ∨ ¬ v 75 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d16235 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 389 ∨ ¬ v 26 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 393 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d16236 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b445 : v 445 := u10x0 (d16233 v h) (neg2 b413) (neg2 b20) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b2 : ¬ v 2 := u12x0 (d16235 v h) (neg2 b6) (neg2 b27) b389 (neg2 b26) (neg2 b20) (neg2 b8) b393 (neg2 b378) (neg2 b377) b59 (neg2 b18)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16237 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b323 : v 323 := u8x0 (d16228 v h) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b413 : ¬ v 413 := u9x0 (d16236 v h) (neg2 b20) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b52 : ¬ v 52 := u12x5 (d16168 v h) b17 (neg2 b508) (neg2 b20) b386 (neg2 b414) b444 (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18) b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16238 (v : Nat → Prop) (h : Inputs v) : v 580 ∨ ¬ v 413 ∨ ¬ v 94 ∨ v 445 ∨ ¬ v 323 ∨ ¬ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : ¬ v 580 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b28 : v 28 := u11x2 (d16229 v h) b445 b580 (neg2 b26) (neg2 b323) (neg2 b508) b444 (neg2 b477) (neg2 b68) (neg2 b18) b476
  have b31 : v 31 := u6x4 (d7643 v h) (neg2 b323) b476 b580 b25 (neg2 b94)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b14 : ¬ v 14 := u4x1 h.g2.c217 (neg2 b8) (neg2 b28) (neg2 b31)
  exact u3x3 h.g24.c2188 (neg2 b413) (neg2 b311) b14

theorem d16239 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 20 ∨ ¬ v 323 ∨ ¬ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b580 : v 580 := u12x0 (d16238 v h) (neg2 b413) (neg2 b94) b445 (neg2 b323) (neg2 b508) (neg2 b8) b444 (neg2 b477) (neg2 b68) (neg2 b18) b476
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b22 : ¬ v 22 := u4x2 (d8200 v h) (neg2 b550) (neg2 b375) (neg2 b335)
  exact u5x5 (d10347 v h) b22 (neg2 b353) b445 b443 b444

theorem d16240 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b323 : v 323 := u8x0 (d16228 v h) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b20 : ¬ v 20 := u8x0 (d16237 v h) (neg2 b508) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u10x0 (d16239 v h) b20 (neg2 b323) (neg2 b508) (neg2 b8) b444 (neg2 b477) (neg2 b68) (neg2 b18) b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b548 : v 548 := u8x0 (d16203 v h) (neg2 b86) b20 (neg2 b414) b444 (neg2 b293) b547 b443
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16241 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 429 ∨ ¬ v 7 ∨ v 21 ∨ v 375 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u9x0 (d16196 v h) (neg2 b7) (neg2 b374) b21 b514 b508 (neg2 b20) b444 (neg2 b68)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49) (neg2 b53)

theorem d16242 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u7x2 (d16102 v h) b323 (neg2 b20) b394 (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : v 347 := u12x0 (d16241 v h) b429 (neg2 b7) b21 b375 (neg2 b20) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b33 : v 33 := u11x10 (d15571 v h) (neg2 b20) (neg2 b8) (neg2 b374) b444 (neg2 b477) (neg2 b377) b443 b60 b508 (neg2 b10)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d16243 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 41 ∨ v 494 ∨ ¬ v 413 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 8 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b63 : ¬ v 63 := u5x0 (d9961 v h) (neg2 b379) b493 b494 b29
  exact u8x8 (d13775 v h) b299 b36 b34 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)

theorem d16244 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b323 : v 323 := u9x0 (d16242 v h) (neg2 b20) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b341 : ¬ v 341 := u9x5 (d16143 v h) (neg2 b323) b508 (neg2 b20) (neg2 b17) (neg2 b8) (neg2 b68) b60 (neg2 b18)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b21 : ¬ v 21 := u12x0 (d16243 v h) (neg2 b26) (neg2 b41) b494 (neg2 b413) (neg2 b17) (neg2 b20) b508 (neg2 b8) (neg2 b58) b60 (neg2 b18)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : ¬ v 10 := u10x8 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) b59
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d16245 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 287 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : ¬ v 2 := u12x0 (d16235 v h) (neg2 b6) (neg2 b27) b389 (neg2 b26) (neg2 b20) (neg2 b8) b393 (neg2 b378) (neg2 b377) b59 (neg2 b18)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16246 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u9x0 (d16242 v h) (neg2 b20) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b445 : v 445 := u9x0 (d16244 v h) (neg2 b20) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b413 : ¬ v 413 := u10x0 (d16245 v h) (neg2 b287) (neg2 b20) (neg2 b8) (neg2 b477) (neg2 b378) (neg2 b377) b59 (neg2 b376) (neg2 b18)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b206 : ¬ v 206 := u4x1 h.g40.c3636 (neg2 b68) (neg2 b375) (neg2 b477)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b241 : ¬ v 241 := u2x0 (d10445 v h) b206
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b21 : ¬ v 21 := u7x0 (d16191 v h) (neg2 b2) b397 (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b62 : ¬ v 62 := u7x0 (d16193 v h) b586 b36 b614 b241 (neg2 b293) b583
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b25 : v 25 := u11x0 (d16194 v h) b62 (neg2 b10) (neg2 b9) (neg2 b34) (neg2 b33) (neg2 b2) (neg2 b3) b341 (neg2 b379) (neg2 b376)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d16248 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 517 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 8 ∨ v 513 ∨ v 525 ∨ ¬ v 25 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 378 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : v 33 := u13x12 (d15393 v h) b63 (neg2 b8) (neg2 b7) (neg2 b26) (neg2 b25) b525 b517 (neg2 b3) b513 (neg2 b2) (neg2 b378) (neg2 b376)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d16249 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 207 ∨ ¬ v 63 ∨ v 28 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 406 ∨ v 494 ∨ v 445 ∨ v 444 ∨ ¬ v 293 ∨ v 579 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 381 ∨ v 59 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b94 : ¬ v 94 := u17x4 (d16225 v h) (neg2 b21) b28 (neg2 b2) (neg2 b26) b494 b445 b406 (neg2 b63) b444 (neg2 b293) b579 (neg2 b379) b443 (neg2 b381) b59 (neg2 b18)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d16250 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 7 ∨ ¬ v 374 ∨ v 406 ∨ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ v 579 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 381 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b63 : v 63 := u12x0 (d16248 v h) b517 (neg2 b3) (neg2 b2) (neg2 b8) b513 b525 (neg2 b25) (neg2 b7) (neg2 b26) (neg2 b378) (neg2 b376)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b21 : ¬ v 21 := u17x0 (d16249 v h) b207 (neg2 b63) b28 (neg2 b2) (neg2 b26) b406 b494 b445 b444 (neg2 b293) b579 (neg2 b379) b443 (neg2 b381) b59 (neg2 b18)
  have b29 : v 29 := u8x7 (d5616 v h) (neg2 b477) b20 b21 b444 b507 b443 b508
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d16251 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 61 ∨ ¬ v 335 ∨ v 20 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16252 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u8x0 (d16246 v h) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b413 : ¬ v 413 := u18x0 (d16250 v h) (neg2 b7) (neg2 b374) b406 b20 b508 (neg2 b8) b444 (neg2 b477) b579 b507 (neg2 b379) b443 (neg2 b378) (neg2 b381) b59 (neg2 b376) (neg2 b18)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b52 : ¬ v 52 := u12x6 (d16219 v h) b323 b508 b20 b486 (neg2 b414) (neg2 b329) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b61 : v 61 := u5x0 (d9932 v h) (neg2 b378) b20 b457 b458
  have b62 : ¬ v 62 := u5x0 (d9933 v h) (neg2 b378) b20 b457 b458
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b19 : v 19 := u6x0 (d16251 v h) (neg2 b61) (neg2 b335) b20 (neg2 b293) (neg2 b378)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16253 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ v 444 ∨ ¬ v 477 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b62 : ¬ v 62 := u6x0 (d16220 v h) b578 b550 b20 (neg2 b293) (neg2 b378)
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16254 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 477 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b21 : ¬ v 21 := u14x0 (d16253 v h) (neg2 b26) (neg2 b323) b20 b508 b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) (neg2 b18) b476
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : ¬ v 10 := u10x8 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) b59
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d16255 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b8 : v 8 := u7x0 (d16222 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b508 : ¬ v 508 := u7x0 (d16240 v h) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b20 : ¬ v 20 := u8x0 (d16246 v h) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b323 : v 323 := u8x0 (d16252 v h) b508 (neg2 b8) b444 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b413 : ¬ v 413 := u16x0 (d16254 v h) (neg2 b323) b20 b508 (neg2 b8) b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) b59 (neg2 b376) (neg2 b18) b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b61 : ¬ v 61 := u6x1 (d16251 v h) b19 (neg2 b335) b20 (neg2 b293) (neg2 b378)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b26 : v 26 := u15x0 (d16221 v h) (neg2 b3) (neg2 b17) b508 (neg2 b6) b20 (neg2 b329) b341 (neg2 b52) b444 (neg2 b477) (neg2 b58) b60 (neg2 b18) b476
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b21 : ¬ v 21 := u14x0 (d16253 v h) (neg2 b26) (neg2 b323) b20 b508 b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) (neg2 b18) b476
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u9x9 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)

theorem d16256 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u7x7 (d16102 v h) b323 (neg2 b20) (neg2 b21) b394 (neg2 b68) (neg2 b376) (neg2 b18)

theorem d16257 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 20 ∨ v 386 ∨ ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b2 : ¬ v 2 := u7x1 (d16167 v h) (neg2 b21) b275 (neg2 b63) (neg2 b20) (neg2 b68) (neg2 b18)
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d16258 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ ¬ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b275 : v 275 := u8x0 (d16257 v h) (neg2 b20) b386 (neg2 b21) (neg2 b63) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u6x5 (d15352 v h) (neg2 b323) b584 (neg2 b275) b612 (neg2 b75)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b173 : ¬ v 173 := u6x2 (d15911 v h) (neg2 b508) (neg2 b25) (neg2 b61) (neg2 b33) b476
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b397 : v 397 := u7x2 (d16191 v h) (neg2 b21) (neg2 b2) (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b17 : ¬ v 17 := u13x4 (d16175 v h) (neg2 b275) (neg2 b3) (neg2 b323) b331 (neg2 b508) (neg2 b20) (neg2 b426) (neg2 b477) (neg2 b58) b60 (neg2 b18) b476
  exact u5x5 (d9479 v h) (neg2 b275) b17 b19 (neg2 b86) (neg2 b323)

theorem d16259 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 353 ∨ ¬ v 2 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 94 ∨ v 20 ∨ ¬ v 426 ∨ ¬ v 63 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b26 : v 26 := u18x0 (d16204 v h) b323 (neg2 b21) b243 (neg2 b94) (neg2 b86) b242 b138 b330 b241 b390 b20 (neg2 b426) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b30 : ¬ v 30 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b25)
  exact u3x3 h.g35.c3120 (neg2 b582) (neg2 b353) b30

theorem d16260 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 17 ∨ v 62 ∨ v 341 ∨ ¬ v 21 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b25 : v 25 := u7x1 (d16176 v h) b62 b26 (neg2 b17) b341 (neg2 b376) (neg2 b18)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  exact u2x2 h.g28.c2489 (neg2 b493) b45

theorem d16261 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b20 : ¬ v 20 := u8x0 (d16258 v h) b8 (neg2 b508) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b323 : v 323 := u16x0 (d16259 v h) (neg2 b3) (neg2 b12) (neg2 b353) (neg2 b2) (neg2 b86) b243 (neg2 b94) b20 (neg2 b426) (neg2 b63) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b17 : v 17 := u3x2 h.g32.c2777 (neg2 b550) (neg2 b323)
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16262 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 63 ∨ v 393 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b386 : v 386 := u8x2 (d16257 v h) b275 (neg2 b20) (neg2 b21) (neg2 b63) (neg2 b68) (neg2 b376) (neg2 b18)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b7 : ¬ v 7 := u7x2 (d16108 v h) (neg2 b21) (neg2 b50) b397 (neg2 b20) (neg2 b68) (neg2 b18)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d16263 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 393 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b275 : v 275 := u8x0 (d16262 v h) (neg2 b20) (neg2 b21) (neg2 b63) b393 (neg2 b68) (neg2 b376) (neg2 b18)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u7x7 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)

theorem d16264 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 136 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 8 ∨ ¬ v 508 ∨ v 70 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 376 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b36 : v 36 := u9x0 (d15592 v h) b295 b28 b20 (neg2 b374) (neg2 b444) (neg2 b293) b70 b69
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b44 : v 44 := u13x3 (d15339 v h) (neg2 b208) b277 b17 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d16265 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b8 : v 8 := u7x0 (d16261 v h) (neg2 b508) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b20 : ¬ v 20 := u8x0 (d16263 v h) (neg2 b8) (neg2 b508) (neg2 b444) b393 (neg2 b68) b60 (neg2 b18)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b323 : v 323 := u16x0 (d16264 v h) (neg2 b3) b9 (neg2 b136) (neg2 b86) b20 (neg2 b8) (neg2 b508) b70 (neg2 b444) (neg2 b477) b59 (neg2 b58) (neg2 b376) b69 b476
  have b17 : v 17 := u3x2 h.g32.c2777 (neg2 b550) (neg2 b323)
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16266 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 52 ∨ ¬ v 414 ∨ v 429 ∨ ¬ v 7 ∨ v 375 ∨ v 508 ∨ v 507 ∨ ¬ v 379 ∨ v 373 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b9 : ¬ v 9 := u4x1 h.g1.c159 (neg2 b7) (neg2 b52) (neg2 b53)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u5x5 (d10590 v h) b9 b375 b373 (neg2 b299) (neg2 b379)

theorem d16267 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 426 ∨ ¬ v 173 ∨ ¬ v 414 ∨ ¬ v 25 ∨ ¬ v 7 ∨ v 21 ∨ v 390 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 583 ∨ v 507 ∨ ¬ v 377 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b27 : v 27 := u4x1 (d15156 v h) (neg2 b173) b21 b29
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b35 : v 35 := u8x0 (d15851 v h) b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241
  have b62 : ¬ v 62 := u7x0 (d16193 v h) b586 b36 b614 b241 (neg2 b293) b583
  exact u13x13 (d15581 v h) (neg2 b27) (neg2 b3) b62 (neg2 b35) b390 (neg2 b34) (neg2 b25) (neg2 b7) (neg2 b426) (neg2 b477) (neg2 b377) b60 b59

theorem d16268 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 10 ∨ v 421 ∨ ¬ v 25 ∨ ¬ v 61 ∨ ¬ v 377 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  exact u2x2 h.g30.c2604 (neg2 b521) b43

theorem d16269 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 207 ∨ ¬ v 173 ∨ v 44 ∨ ¬ v 85 ∨ ¬ v 7 ∨ v 21 ∨ v 390 ∨ v 375 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b10 : v 10 := u11x0 (d16266 v h) (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b373 b60
  have b3 : ¬ v 3 := u19x0 (d16267 v h) (neg2 b10) (neg2 b426) (neg2 b173) (neg2 b414) (neg2 b25) (neg2 b7) b21 b390 (neg2 b20) b508 (neg2 b61) (neg2 b477) b583 b507 (neg2 b377) b59 b60 (neg2 b18)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b17 : ¬ v 17 := u4x0 h.g4.c395 (neg2 b20) (neg2 b49) (neg2 b52)
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b280 : v 280 := u7x2 (d10011 v h) b3 (neg2 b85) b277 b276 b279 (neg2 b275)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b33 : v 33 := u3x2 h.g15.c1331 (neg2 b280) (neg2 b102)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b208 : v 208 := u5x2 (d10314 v h) b44 (neg2 b103) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u10x0 (d16268 v h) (neg2 b45) (neg2 b33) (neg2 b49) (neg2 b10) b421 (neg2 b25) (neg2 b61) (neg2 b377) b60
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16270 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 576 ∨ ¬ v 8 ∨ ¬ v 93 ∨ ¬ v 275 ∨ v 63 ∨ v 21 ∨ ¬ v 20 ∨ v 525 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16271 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u6x2 (d16256 v h) b323 (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b207 : ¬ v 207 := u4x1 h.g41.c3764 (neg2 b137) (neg2 b414) (neg2 b477)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b426 : ¬ v 426 := u17x0 (d16269 v h) b207 (neg2 b173) b44 (neg2 b85) (neg2 b7) b21 b390 b375 (neg2 b20) b508 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b576 : ¬ v 576 := u7x0 (d16116 v h) b184 b182 (neg2 b444) (neg2 b20) b79 (neg2 b8)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b3 : ¬ v 3 := u10x0 (d16270 v h) b576 (neg2 b8) (neg2 b93) (neg2 b275) b63 b21 (neg2 b20) b525 (neg2 b378)
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b42)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2122 (neg2 b401) b46

theorem d16273 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 426 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b397 : v 397 := u7x2 (d16191 v h) (neg2 b21) (neg2 b2) (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d16274 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 293 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b375 : ¬ v 375 := u7x0 (d16273 v h) (neg2 b426) (neg2 b21) (neg2 b20) b508 (neg2 b68) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16275 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 508 ∨ v 206 ∨ ¬ v 477 ∨ v 607 ∨ v 579 ∨ v 551 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b554 : ¬ v 554 := u3x0 h.g32.c2822 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b63 : v 63 := u8x3 (d13775 v h) b299 b36 b34 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d16276 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 275 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b2 : ¬ v 2 := u7x1 (d16191 v h) (neg2 b21) b397 (neg2 b20) (neg2 b52) (neg2 b68) (neg2 b18)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d16277 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 508 ∨ v 206 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : ¬ v 426 := u8x0 (d16274 v h) (neg2 b21) (neg2 b20) b508 (neg2 b293) (neg2 b68) (neg2 b376) (neg2 b18)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b275 : ¬ v 275 := u17x0 (d16275 v h) (neg2 b3) (neg2 b8) (neg2 b21) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) b607 b579 b551 b507 (neg2 b379) (neg2 b378) b60 (neg2 b18)
  have b63 : ¬ v 63 := u8x3 (d16262 v h) b275 (neg2 b20) (neg2 b21) b393 (neg2 b68) (neg2 b376) (neg2 b18)
  have b52 : ¬ v 52 := u7x0 (d16276 v h) b275 (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  exact u7x7 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b33 b373

theorem d16278 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 508 ∨ v 206 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : ¬ v 426 := u8x0 (d16274 v h) (neg2 b21) (neg2 b20) b508 (neg2 b293) (neg2 b68) (neg2 b376) (neg2 b18)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b3 : ¬ v 3 := u10x0 (d16277 v h) (neg2 b21) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b275 : ¬ v 275 := u2x1 h.g25.c2203 (neg2 b417)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b52 : ¬ v 52 := u7x0 (d16276 v h) b275 (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d16279 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 578 ∨ v 550 ∨ v 17 ∨ ¬ v 275 ∨ ¬ v 61 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d16280 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 421 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 275 ∨ v 486 ∨ ¬ v 3 ∨ ¬ v 52 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 276 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : ¬ v 44 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b62 : v 62 := u5x0 (d9952 v h) (neg2 b376) b485 b26 b486
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  exact u8x8 (d15787 v h) (neg2 b323) b560 b616 b588 (neg2 b275) b277 b41 b276

theorem d16281 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 576 ∨ v 548 ∨ ¬ v 275 ∨ ¬ v 323 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d16282 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 508 ∨ v 507 ∨ v 475 ∨ ¬ v 378 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u9x9 (d13517 v h) b36 b34 b508 (neg2 b378) b8 b476 b475 b507 b60

theorem d16283 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 275 ∨ v 8 ∨ v 63 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 276 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b421 : v 421 := u14x1 (d16280 v h) (neg2 b19) b26 (neg2 b2) (neg2 b275) b486 (neg2 b3) (neg2 b52) (neg2 b323) (neg2 b20) b276 (neg2 b68) b60 (neg2 b18)
  exact u2x2 h.g25.c2213 (neg2 b421) b281

theorem d16284 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b21 : ¬ v 21 := u9x0 (d16278 v h) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b17 : ¬ v 17 := u11x0 (d16282 v h) (neg2 b33) b8 (neg2 b20) b508 b507 b475 (neg2 b378) b60 (neg2 b18) b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b2 : ¬ v 2 := u13x0 (d16283 v h) (neg2 b19) (neg2 b33) (neg2 b275) b8 b63 (neg2 b323) (neg2 b20) b276 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b207 : ¬ v 207 := u4x1 h.g41.c3764 (neg2 b137) (neg2 b414) (neg2 b477)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u17x17 (d16269 v h) (neg2 b426) b207 (neg2 b173) b44 (neg2 b85) (neg2 b7) b21 b390 b375 (neg2 b20) b508 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18)

theorem d16285 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ v 7 ∨ ¬ v 375 ∨ v 21 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 508 ∨ v 70 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 583 ∨ v 547 ∨ v 507 ∨ v 475 ∨ ¬ v 378 ∨ v 575 ∨ v 59 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b36 : v 36 := u9x2 (d13513 v h) b508 b33 (neg2 b378) b7 b476 b475 b507 b59
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b548 : v 548 := u13x1 (d15408 v h) b21 b550 b578 b614 (neg2 b509) (neg2 b375) (neg2 b477) b547 b575 (neg2 b444) b70 b69
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  exact u3x3 h.g32.c2763 (neg2 b548) (neg2 b61) b19

theorem d16288 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 281 ∨ ¬ v 33 ∨ v 295 ∨ ¬ v 375 ∨ v 401 ∨ v 506 ∨ ¬ v 3 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 293 ∨ ¬ v 382 ∨ v 583 ∨ v 559 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 380 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b35 : v 35 := u8x1 (d15898 v h) b37 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b51 : ¬ v 51 := u17x2 (d15852 v h) (neg2 b54) b295 (neg2 b35) b614 b36 b508 (neg2 b20) (neg2 b382) b559 b507 (neg2 b444) b506 (neg2 b52) (neg2 b293) (neg2 b378) b241
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16289 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 33 ∨ v 295 ∨ ¬ v 375 ∨ v 401 ∨ ¬ v 3 ∨ ¬ v 414 ∨ v 8 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 382 ∨ v 583 ∨ v 559 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 380 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b509 : v 509 := u25x0 (d16288 v h) b281 (neg2 b33) b295 (neg2 b375) b401 b506 (neg2 b3) (neg2 b414) (neg2 b329) (neg2 b52) (neg2 b20) b508 (neg2 b444) (neg2 b293) (neg2 b382) b583 b559 b507 (neg2 b378) (neg2 b377) (neg2 b380) b59 b60 (neg2 b18)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  exact u7x7 (d15587 v h) b35 b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583

theorem d16290 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 295 ∨ ¬ v 375 ∨ v 401 ∨ ¬ v 3 ∨ ¬ v 414 ∨ v 8 ∨ v 63 ∨ v 482 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 382 ∨ v 583 ∨ v 559 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 380 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b281 : v 281 := u22x0 (d16289 v h) (neg2 b33) b295 (neg2 b375) b401 (neg2 b3) (neg2 b414) b8 (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b382) b583 b559 b507 (neg2 b378) (neg2 b377) (neg2 b380) b59 b60 (neg2 b18)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b62 : v 62 := u14x5 (d15868 v h) (neg2 b281) b398 (neg2 b34) (neg2 b10) (neg2 b3) (neg2 b379) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  exact u7x7 (d16193 v h) (neg2 b62) b586 b36 b614 b241 (neg2 b293) b583

theorem d16291 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b21 : ¬ v 21 := u9x0 (d16278 v h) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b275 : ¬ v 275 := u9x0 (d16284 v h) b8 (neg2 b20) b508 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b295 : ¬ v 295 := u3x0 h.g16.c1441 (neg2 b58) b7
  have b33 : ¬ v 33 := u24x0 (d16290 v h) b295 (neg2 b375) b401 (neg2 b3) (neg2 b414) b8 b63 b482 (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b382) b583 b559 b507 (neg2 b379) (neg2 b378) (neg2 b377) (neg2 b380) b59 b60 (neg2 b18)
  have b36 : v 36 := u9x2 (d13513 v h) b508 b33 (neg2 b378) b7 b476 b475 b507 b59
  have b17 : v 17 := u20x1 (d16285 v h) b33 b7 (neg2 b375) b21 (neg2 b323) (neg2 b20) b508 b70 (neg2 b444) (neg2 b477) b583 b547 b507 b475 (neg2 b378) b575 b59 b69 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u8x8 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d16292 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 8 ∨ v 63 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 293 ∨ ¬ v 68 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  exact u8x8 (d15901 v h) (neg2 b275) b564 b592 b620 (neg2 b347) b349 b49 b348

theorem d16293 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 6 ∨ v 19 ∨ ¬ v 347 ∨ v 518 ∨ v 36 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 375 ∨ v 21 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b136 : ¬ v 136 := u4x1 h.g40.c3556 (neg2 b68) (neg2 b375) (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b27 : v 27 := u5x4 (d6339 v h) (neg2 b61) b136 b36 b6
  have b10 : v 10 := u8x7 (d6313 v h) b21 b136 b507 (neg2 b444) b6 b19 (neg2 b18)
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u8x8 (d15898 v h) b37 b35 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241

theorem d16294 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b21 : ¬ v 21 := u9x0 (d16278 v h) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b8 : v 8 := u6x0 (d16291 v h) (neg2 b20) (neg2 b68) b60 b69 b476
  have b275 : ¬ v 275 := u10x0 (d16292 v h) (neg2 b8) b63 (neg2 b323) (neg2 b20) b508 (neg2 b61) (neg2 b293) (neg2 b68) b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b295 : ¬ v 295 := u3x0 h.g16.c1441 (neg2 b58) b7
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b33 : v 33 := u20x0 (d16285 v h) b17 b7 (neg2 b375) b21 (neg2 b323) (neg2 b20) b508 b70 (neg2 b444) (neg2 b477) b583 b547 b507 b475 (neg2 b378) b575 b59 b69 b476
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b6 : ¬ v 6 := u4x0 h.g3.c294 (neg2 b8) (neg2 b51) (neg2 b52)
  have b413 : ¬ v 413 := u15x0 (d16293 v h) b6 b19 (neg2 b347) b518 b36 (neg2 b33) (neg2 b3) (neg2 b375) b21 (neg2 b444) (neg2 b477) (neg2 b68) (neg2 b376) (neg2 b18)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b281 : v 281 := u25x1 (d16288 v h) b509 (neg2 b33) b295 (neg2 b375) b401 b506 (neg2 b3) (neg2 b414) (neg2 b329) (neg2 b52) (neg2 b20) b508 (neg2 b444) (neg2 b293) (neg2 b382) b583 b559 b507 (neg2 b378) (neg2 b377) (neg2 b380) b59 b60 (neg2 b18)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b62 : v 62 := u14x5 (d15868 v h) (neg2 b281) b398 (neg2 b34) (neg2 b10) (neg2 b3) (neg2 b379) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  exact u7x7 (d16193 v h) (neg2 b62) b586 b36 b614 b241 (neg2 b293) b583

theorem d16295 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b21 : ¬ v 21 := u9x0 (d16278 v h) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b8 : v 8 := u6x0 (d16291 v h) (neg2 b20) (neg2 b68) b60 b69 b476
  have b275 : ¬ v 275 := u10x0 (d16292 v h) (neg2 b8) b63 (neg2 b323) (neg2 b20) b508 (neg2 b61) (neg2 b293) (neg2 b68) b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : ¬ v 2 := u8x0 (d16294 v h) (neg2 b3) b17 (neg2 b20) (neg2 b68) b60 b69 b476
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  exact u3x3 h.g29.c2562 (neg2 b509) (neg2 b281) b34

theorem d16296 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b8 : v 8 := u6x0 (d16291 v h) (neg2 b20) (neg2 b68) b60 b69 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b21 : ¬ v 21 := u9x0 (d16278 v h) (neg2 b323) (neg2 b20) b508 b206 (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b3 : ¬ v 3 := u7x0 (d16295 v h) b17 (neg2 b20) (neg2 b68) b60 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b27 : ¬ v 27 := u4x2 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b31)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u7x7 (d14000 v h) (neg2 b544) b158 (neg2 b444) (neg2 b20) b34 (neg2 b36) b159

theorem d16297 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b323 : v 323 := u8x0 (d16271 v h) (neg2 b20) b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b8 : v 8 := u6x0 (d16291 v h) (neg2 b20) (neg2 b68) b60 b69 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b17 : v 17 := u6x0 (d16296 v h) (neg2 b20) (neg2 b68) b60 b69 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b341 : ¬ v 341 := u9x5 (d16143 v h) (neg2 b323) b508 (neg2 b20) (neg2 b17) (neg2 b8) (neg2 b68) b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  exact u5x5 (d9965 v h) (neg2 b64) (neg2 b380) b30 b497 b498

theorem d16298 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 21 ∨ v 8 ∨ v 323 ∨ v 207 ∨ v 62 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : v 26 := u13x2 (d16212 v h) (neg2 b2) (neg2 b21) b323 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b59 (neg2 b58) (neg2 b376) (neg2 b18)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  exact u21x21 (d15582 v h) (neg2 b3) b207 b62 b586 b390 b614 (neg2 b34) (neg2 b7) (neg2 b275) (neg2 b426) (neg2 b61) (neg2 b477) b579 (neg2 b379) b475 (neg2 b377) b60 (neg2 b10) b33 b59 b476

theorem d16299 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 21 ∨ v 8 ∨ v 323 ∨ v 207 ∨ v 62 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : ¬ v 2 := u15x0 (d16298 v h) (neg2 b3) (neg2 b21) b8 b323 b207 b62 b508 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18) b476
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b10 : v 10 := u11x0 (d16266 v h) (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b373 b60
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u5x5 (d9960 v h) b62 (neg2 b379) b493 b494 b29

theorem d16300 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 8 ∨ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b3 : ¬ v 3 := u14x0 (d16299 v h) (neg2 b21) b8 b323 b207 b62 b508 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18) b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b279 : v 279 := u7x5 (d10011 v h) b3 (neg2 b85) b280 b277 b276 (neg2 b275)
  exact u3x3 h.g15.c1322 (neg2 b279) (neg2 b93) b17

theorem d16301 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 2 ∨ v 21 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 7 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 293 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u9x9 (d15862 v h) b36 b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241

theorem d16302 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 3 ∨ ¬ v 414 ∨ ¬ v 52 ∨ ¬ v 25 ∨ ¬ v 7 ∨ v 375 ∨ v 508 ∨ ¬ v 477 ∨ v 507 ∨ ¬ v 379 ∨ v 373 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b10 : v 10 := u11x0 (d16266 v h) (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b373 b60
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d16303 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 21 ∨ v 8 ∨ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b299 : ¬ v 299 := u13x0 (d16302 v h) (neg2 b3) (neg2 b414) (neg2 b52) (neg2 b25) (neg2 b7) b375 b508 (neg2 b477) b507 (neg2 b379) b373 b60
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b33 : ¬ v 33 := u21x19 (d15869 v h) b509 b63 (neg2 b10) (neg2 b3) (neg2 b36) b20 b583 b507 (neg2 b379) (neg2 b377) (neg2 b380) (neg2 b381) (neg2 b444) b550 b578 b8 (neg2 b477) b60 (neg2 b378) b59
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  exact u21x21 (d15582 v h) (neg2 b3) b207 b62 b586 b390 b614 (neg2 b34) (neg2 b7) (neg2 b275) (neg2 b426) (neg2 b61) (neg2 b477) b579 (neg2 b379) b475 (neg2 b377) b60 (neg2 b10) b33 b59 b476

theorem d16304 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b21 : ¬ v 21 := u10x0 (d16300 v h) b8 b323 b20 b508 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b3 : ¬ v 3 := u11x0 (d16303 v h) b21 b8 b323 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b279 : v 279 := u7x5 (d10011 v h) b3 (neg2 b85) b280 b277 b276 (neg2 b275)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b17 : v 17 := u3x2 h.g15.c1322 (neg2 b279) (neg2 b93)
  have b19 : v 19 := u8x1 (d12745 v h) b21 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d16305 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 410 ∨ v 398 ∨ v 375 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b614 : ¬ v 614 := u11x0 (d15397 v h) (neg2 b8) (neg2 b7) (neg2 b45) b410 (neg2 b347) b509 b508 (neg2 b382) b60 b59
  have b10 : ¬ v 10 := u20x16 (d15595 v h) (neg2 b3) b20 b614 (neg2 b45) b349 (neg2 b25) (neg2 b374) (neg2 b347) (neg2 b8) (neg2 b444) (neg2 b293) b607 b591 b579 b563 b619 b33 b70 b69
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b63 : v 63 := u12x0 (d16248 v h) b517 (neg2 b3) (neg2 b2) (neg2 b8) b513 b525 (neg2 b25) (neg2 b7) (neg2 b26) (neg2 b378) (neg2 b376)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d16306 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 410 ∨ v 398 ∨ v 386 ∨ v 375 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b2 : ¬ v 2 := u18x0 (d16305 v h) b33 (neg2 b3) (neg2 b21) (neg2 b8) (neg2 b7) b410 b398 b375 b20 b508 (neg2 b444) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18) b69
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  exact u2x2 h.g28.c2489 (neg2 b493) b45

theorem d16307 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 410 ∨ v 398 ∨ v 386 ∨ v 375 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b33 : v 33 := u18x0 (d16306 v h) (neg2 b3) (neg2 b21) (neg2 b8) (neg2 b7) b410 b398 b386 b375 b20 b508 (neg2 b444) (neg2 b477) b59 (neg2 b58) b60 (neg2 b18) b69
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b295 : v 295 := u9x1 (d15592 v h) b36 b28 b20 (neg2 b374) (neg2 b444) (neg2 b293) b70 b69
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b616 : ¬ v 616 := u2x0 h.g39.c3477 (neg2 b82)
  have b560 : ¬ v 560 := u2x0 h.g33.c2883 (neg2 b82)
  have b588 : ¬ v 588 := u2x0 h.g36.c3180 (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g5.c452 (neg2 b25) (neg2 b41) (neg2 b45)
  have b35 : v 35 := u8x1 (d15898 v h) b37 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16308 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 410 ∨ v 398 ∨ v 386 ∨ v 375 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b3 : ¬ v 3 := u16x0 (d16307 v h) (neg2 b21) (neg2 b8) (neg2 b7) b410 b398 b386 b375 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18) b69
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16309 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 19 ∨ v 509 ∨ ¬ v 3 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 25 ∨ v 513 ∨ ¬ v 7 ∨ v 390 ∨ v 508 ∨ ¬ v 477 ∨ v 507 ∨ v 411 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  exact u12x12 (d16248 v h) b63 b517 (neg2 b3) (neg2 b2) (neg2 b8) b513 b525 (neg2 b25) (neg2 b7) (neg2 b26) (neg2 b378) (neg2 b376)

theorem d16310 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 275 ∨ ¬ v 7 ∨ v 390 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b2 : ¬ v 2 := u20x0 (d16309 v h) (neg2 b36) (neg2 b19) b509 (neg2 b3) b63 (neg2 b8) (neg2 b25) b513 (neg2 b7) b390 b508 (neg2 b477) b507 b411 (neg2 b378) (neg2 b377) b59 b60 (neg2 b18)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b27 : v 27 := u4x1 (d15156 v h) (neg2 b173) b21 b29
  have b51 : v 51 := u9x0 (d15593 v h) b52 b349 (neg2 b347) (neg2 b61) (neg2 b293) b591 b563 b619
  exact u4x4 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49) (neg2 b51)

theorem d16311 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 374 ∨ v 390 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b33 : v 33 := u14x0 (d16310 v h) (neg2 b3) b21 (neg2 b8) (neg2 b275) (neg2 b7) b390 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b295 : v 295 := u9x1 (d15592 v h) b36 b28 b20 (neg2 b374) (neg2 b444) (neg2 b293) b70 b69
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b616 : ¬ v 616 := u2x0 h.g39.c3477 (neg2 b82)
  have b560 : ¬ v 560 := u2x0 h.g33.c2883 (neg2 b82)
  have b588 : ¬ v 588 := u2x0 h.g36.c3180 (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b29 : ¬ v 29 := u4x1 h.g5.c452 (neg2 b25) (neg2 b41) (neg2 b45)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  exact u7x7 (d10097 v h) b21 (neg2 b86) b352 (neg2 b347) b349 b351 b348

theorem d16312 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 93 ∨ v 3 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 275 ∨ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 293 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b10 : v 10 := u6x4 (d15407 v h) b3 b508 (neg2 b58) b60 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b19 : v 19 := u8x1 (d12745 v h) b21 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  exact u9x9 (d15591 v h) b35 b20 b614 (neg2 b275) (neg2 b347) (neg2 b8) (neg2 b61) (neg2 b10) b33

theorem d16313 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 33 ∨ v 352 ∨ v 351 ∨ ¬ v 137 ∨ ¬ v 414 ∨ ¬ v 329 ∨ ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 508 ∨ v 348 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d16314 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u5x0 (d16297 v h) (neg2 b68) b60 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b8 : v 8 := u9x0 (d16304 v h) b323 b20 b508 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b21 : ¬ v 21 := u15x0 (d16308 v h) (neg2 b8) (neg2 b7) b410 b398 b386 b375 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18) b69
  have b3 : ¬ v 3 := u14x0 (d16311 v h) b21 (neg2 b8) (neg2 b7) (neg2 b374) b390 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18) b69
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b33 : v 33 := u13x0 (d16312 v h) (neg2 b93) b3 b21 (neg2 b8) (neg2 b275) b20 b508 (neg2 b61) (neg2 b293) (neg2 b58) b60 (neg2 b18)
  have b509 : v 509 := u13x0 (d16313 v h) (neg2 b33) b352 b351 (neg2 b137) (neg2 b414) (neg2 b329) (neg2 b49) (neg2 b8) (neg2 b7) b508 b348 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d16315 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 21 ∨ ¬ v 426 ∨ ¬ v 323 ∨ v 62 ∨ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 607 ∨ v 579 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b17 : ¬ v 17 := u8x1 (d16260 v h) b26 b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b28 : ¬ v 28 := u4x0 h.g5.c495 (neg2 b29) (neg2 b52) (neg2 b53)
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16316 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u17x0 (d16315 v h) (neg2 b21) (neg2 b426) (neg2 b323) b62 b20 b508 (neg2 b61) (neg2 b477) b607 b579 b507 (neg2 b379) (neg2 b378) b59 (neg2 b376) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b299 : ¬ v 299 := u13x0 (d16302 v h) (neg2 b3) (neg2 b414) (neg2 b52) (neg2 b25) (neg2 b7) b375 b508 (neg2 b477) b507 (neg2 b379) b373 b60
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b281 : ¬ v 281 := u14x0 (d15868 v h) b398 (neg2 b34) (neg2 b10) (neg2 b3) b62 (neg2 b379) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b63 : v 63 := u21x1 (d15869 v h) b509 (neg2 b10) (neg2 b3) (neg2 b36) b20 b583 b507 (neg2 b379) (neg2 b377) (neg2 b380) (neg2 b381) (neg2 b444) b550 b578 b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59
  exact u20x20 (d16209 v h) (neg2 b21) (neg2 b63) b429 b26 b276 (neg2 b25) (neg2 b7) b398 b375 b508 b494 b486 (neg2 b414) (neg2 b329) (neg2 b52) (neg2 b293) b59 (neg2 b58) b60 (neg2 b18)

theorem d16317 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 33 ∨ v 21 ∨ ¬ v 3 ∨ v 8 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  exact u21x21 (d15869 v h) b509 b63 (neg2 b10) (neg2 b3) (neg2 b36) b20 b583 b507 (neg2 b379) (neg2 b377) (neg2 b380) (neg2 b381) (neg2 b444) b550 b578 b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59

theorem d16318 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 33 ∨ ¬ v 25 ∨ v 63 ∨ v 518 ∨ v 486 ∨ v 62 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d16319 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 375 ∨ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b21 : ¬ v 21 := u10x0 (d16316 v h) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b509 : v 509 := u11x0 (d16317 v h) (neg2 b33) b21 (neg2 b3) b8 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b281 : ¬ v 281 := u5x0 (d9345 v h) (neg2 b33) (neg2 b509) (neg2 b25) (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b42 : v 42 := u8x0 (d16318 v h) (neg2 b33) (neg2 b25) b63 b518 b486 b62 (neg2 b376)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b42) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b17 : v 17 := u6x0 (d16281 v h) b576 b548 (neg2 b275) (neg2 b323) (neg2 b68)
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  exact u7x7 (d15587 v h) b35 b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583

theorem d16320 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 389 ∨ ¬ v 2 ∨ v 7 ∨ v 63 ∨ v 518 ∨ ¬ v 52 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 583 ∨ v 507 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b36 : v 36 := u9x2 (d13513 v h) b508 b33 (neg2 b378) b7 b476 b475 b507 b59
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b17 : ¬ v 17 := u8x5 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b18) (neg2 b376)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16321 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 41 ∨ v 347 ∨ ¬ v 36 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 52 ∨ v 8 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  exact u10x10 (d15871 v h) b347 b39 b35 b437 b421 (neg2 b41) b63 (neg2 b3) (neg2 b58) b60

theorem d16322 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 347 ∨ ¬ v 509 ∨ ¬ v 33 ∨ v 63 ∨ v 8 ∨ ¬ v 323 ∨ v 207 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b281 : v 281 := u11x0 (d16321 v h) (neg2 b41) b347 (neg2 b36) (neg2 b33) b63 (neg2 b3) (neg2 b52) b8 (neg2 b58) b60
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b10 : ¬ v 10 := u21x4 (d15870 v h) (neg2 b281) b610 b582 (neg2 b509) (neg2 b3) (neg2 b36) b207 b62 b607 b579 (neg2 b379) (neg2 b377) (neg2 b61) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : ¬ v 53 := u15x2 (d15876 v h) (neg2 b281) b28 (neg2 b509) b207 b607 b579 (neg2 b379) (neg2 b377) (neg2 b61) b386 (neg2 b477) (neg2 b376) (neg2 b33) b59
  exact u2x2 h.g25.c2240 (neg2 b430) b53

theorem d16323 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 509 ∨ ¬ v 33 ∨ v 405 ∨ v 389 ∨ ¬ v 2 ∨ v 63 ∨ v 8 ∨ ¬ v 323 ∨ v 207 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 59 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b25 : v 25 := u14x0 (d16322 v h) b347 (neg2 b509) (neg2 b33) b63 b8 (neg2 b323) b207 b62 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60
  have b281 : ¬ v 281 := u5x0 (d9345 v h) (neg2 b33) (neg2 b509) (neg2 b25) (neg2 b477)
  have b42 : v 42 := u8x0 (d16318 v h) (neg2 b33) (neg2 b25) b63 b518 b486 b62 (neg2 b376)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b55 : v 55 := u2x1 h.g24.c2136 (neg2 b406)
  exact u4x4 h.g6.c577 (neg2 b43) (neg2 b47) (neg2 b51) (neg2 b55)

theorem d16324 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b21 : ¬ v 21 := u10x0 (d16316 v h) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b275 : ¬ v 275 := u11x0 (d16319 v h) (neg2 b375) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b33 : v 33 := u21x0 (d16320 v h) b389 (neg2 b2) b7 b63 b518 (neg2 b52) (neg2 b323) b20 b508 (neg2 b61) (neg2 b477) b583 b507 b475 (neg2 b378) (neg2 b377) b59 (neg2 b376) (neg2 b18) b476
  have b509 : v 509 := u11x0 (d16317 v h) (neg2 b33) b21 (neg2 b3) b8 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b347 : v 347 := u16x0 (d16323 v h) (neg2 b509) (neg2 b33) b405 b389 (neg2 b2) b63 b8 (neg2 b323) b207 b62 (neg2 b61) (neg2 b477) b59 (neg2 b58) b60
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b365 : ¬ v 365 := u5x0 (d15839 v h) (neg2 b10) (neg2 b9) (neg2 b375) (neg2 b414)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  exact u7x7 (d15587 v h) b35 b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583

theorem d16325 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u10x0 (d16316 v h) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b375 : ¬ v 375 := u11x1 (d16319 v h) (neg2 b275) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b299 : ¬ v 299 := u13x0 (d16302 v h) (neg2 b3) (neg2 b414) (neg2 b52) (neg2 b25) (neg2 b7) b375 b508 (neg2 b477) b507 (neg2 b379) b373 b60
  have b509 : v 509 := u11x0 (d16317 v h) (neg2 b33) b21 (neg2 b3) b8 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d16326 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b21 : ¬ v 21 := u10x0 (d16316 v h) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b7 : v 7 := u10x0 (d16324 v h) b8 (neg2 b323) b20 b508 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b275 : ¬ v 275 := u11x0 (d16325 v h) (neg2 b7) b8 (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b509 : v 509 := u11x0 (d16301 v h) (neg2 b2) b21 (neg2 b414) (neg2 b329) (neg2 b7) b20 b508 (neg2 b444) (neg2 b293) (neg2 b68)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16327 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b295 : v 295 := u7x3 (d10031 v h) b20 (neg2 b86) b298 (neg2 b293) b297 b294
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b7 : v 7 := u3x2 h.g16.c1441 (neg2 b295) (neg2 b58)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b414 : v 414 := u10x0 (d15914 v h) (neg2 b136) (neg2 b2) b36 b20 (neg2 b444) (neg2 b477) b60 b70 b69
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : ¬ v 26 := u4x1 h.g5.c449 (neg2 b25) (neg2 b41) (neg2 b42)
  exact u19x19 (d16208 v h) (neg2 b2) (neg2 b21) b241 b26 (neg2 b7) b398 b375 b508 b486 (neg2 b414) (neg2 b329) (neg2 b293) b583 b507 (neg2 b379) b373 b59 (neg2 b376) (neg2 b18)

theorem d16328 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 375 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d16329 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 29 ∨ v 429 ∨ ¬ v 53 ∨ ¬ v 375 ∨ ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 62 ∨ v 20 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b28 : ¬ v 28 := u4x0 h.g5.c495 (neg2 b29) (neg2 b52) (neg2 b53)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b17 : ¬ v 17 := u8x1 (d16260 v h) b26 b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16330 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b275 : ¬ v 275 := u12x0 (d16327 v h) (neg2 b21) (neg2 b8) (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18) b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u9x0 (d16328 v h) (neg2 b375) (neg2 b21) b20 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b7 : v 7 := u19x0 (d16329 v h) (neg2 b29) b429 (neg2 b53) (neg2 b375) (neg2 b21) (neg2 b8) (neg2 b323) b62 b20 (neg2 b61) (neg2 b293) b607 b579 (neg2 b379) (neg2 b378) b59 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b31 : ¬ v 31 := u4x1 h.g6.c500 (neg2 b29) (neg2 b53) (neg2 b55)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b17 : v 17 := u7x0 (d10065 v h) (neg2 b86) b328 b325 b324 b327 (neg2 b323)
  exact u7x7 (d13506 v h) b347 b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d16331 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 21 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b414 : ¬ v 414 := u9x5 (d15862 v h) b36 b20 (neg2 b68) (neg2 b444) b550 (neg2 b293) b547 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  exact u10x10 (d15914 v h) b414 (neg2 b136) (neg2 b2) b36 b20 (neg2 b444) (neg2 b477) b60 b70 b69

theorem d16332 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16333 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 20 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 68 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b544 : ¬ v 544 := u5x0 (d15917 v h) (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b61)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26)
  exact u3x3 h.g28.c2439 (neg2 b477) (neg2 b305) b30

theorem d16334 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 6 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 509 ∨ v 389 ∨ v 385 ∨ ¬ v 8 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 373 ∨ ¬ v 377 ∨ v 59 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b10 : ¬ v 10 := u10x8 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) b59
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  exact u7x7 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b33 b373

theorem d16335 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 347 ∨ ¬ v 3 ∨ v 6 ∨ v 33 ∨ ¬ v 509 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 382 ∨ v 547 ∨ v 575 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u18x18 (d15374 v h) b21 (neg2 b8) (neg2 b477) b550 b578 b538 b530 (neg2 b3) b614 (neg2 b509) b514 b6 (neg2 b382) (neg2 b380) b547 b575 (neg2 b444) b33

theorem d16336 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 51 ∨ ¬ v 35 ∨ v 385 ∨ ¬ v 36 ∨ v 59 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b50 : ¬ v 50 := u4x2 h.g6.c540 (neg2 b34) (neg2 b35) (neg2 b51)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  exact u2x2 h.g23.c2081 (neg2 b386) b50

theorem d16337 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 414 ∨ ¬ v 7 ∨ ¬ v 375 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d16338 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 509 ∨ ¬ v 375 ∨ ¬ v 36 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 382 ∨ v 583 ∨ v 547 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 378 ∨ v 575 ∨ v 373 ∨ ¬ v 377 ∨ ¬ v 380 ∨ v 59 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b275 : ¬ v 275 := u6x0 (d16332 v h) (neg2 b36) (neg2 b8) (neg2 b323) b508 b60
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b51 : v 51 := u16x0 (d16334 v h) b6 (neg2 b35) b33 (neg2 b509) b389 b385 (neg2 b8) b508 (neg2 b477) (neg2 b379) (neg2 b378) b373 (neg2 b377) b59 b60
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b34 : ¬ v 34 := u8x0 (d16336 v h) (neg2 b7) (neg2 b51) (neg2 b35) b385 (neg2 b36) b59 (neg2 b376)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b17 : ¬ v 17 := u8x5 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b18) (neg2 b376)
  have b347 : ¬ v 347 := u5x0 (d16337 v h) (neg2 b414) (neg2 b7) (neg2 b375) (neg2 b8)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  exact u15x15 (d16335 v h) b17 b347 (neg2 b3) b6 b33 (neg2 b509) b21 (neg2 b8) (neg2 b323) (neg2 b444) (neg2 b477) (neg2 b382) b547 b575 (neg2 b380)

theorem d16339 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b477 : v 477 := u5x0 (d16165 v h) (neg2 b68) b60 b69 b476
  have b444 : v 444 := u6x0 (d16255 v h) (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b508 : ¬ v 508 := u5x0 (d16265 v h) (neg2 b68) b60 b69 b476
  have b20 : ¬ v 20 := u5x0 (d16297 v h) (neg2 b68) b60 b69 b476
  have b323 : v 323 := u5x0 (d16314 v h) (neg2 b68) b60 b69 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b8 : v 8 := u9x0 (d16326 v h) (neg2 b323) b20 b508 (neg2 b477) (neg2 b68) b60 (neg2 b18) b476
  have b21 : ¬ v 21 := u11x0 (d16330 v h) (neg2 b8) (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 (neg2 b18) b69
  have b36 : v 36 := u9x0 (d16331 v h) b21 b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60 b69
  have b275 : ¬ v 275 := u6x0 (d16332 v h) (neg2 b36) (neg2 b8) (neg2 b323) b508 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b509 : v 509 := u11x0 (d16333 v h) (neg2 b36) b21 (neg2 b8) (neg2 b323) b20 b508 (neg2 b444) (neg2 b477) (neg2 b68) b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u23x0 (d16338 v h) (neg2 b509) (neg2 b375) (neg2 b36) b21 (neg2 b8) (neg2 b323) b508 (neg2 b444) (neg2 b477) (neg2 b382) b583 b547 (neg2 b379) b411 (neg2 b378) b575 b373 (neg2 b377) (neg2 b380) b59 b60 (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  exact u10x10 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) (neg2 b10) b59

theorem d16340 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b70 : v 70 := u4x3 (d10549 v h) (neg2 b63) b68 b69
  have b17 : v 17 := u4x1 (d10471 v h) (neg2 b73) b68 b69
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16342 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b17 : ¬ v 17 := u4x1 (d13466 v h) (neg2 b475) (neg2 b18) (neg2 b376)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  exact u4x4 (d10471 v h) (neg2 b73) b17 b68 b69

theorem d16343 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 33 ∨ v 509 ∨ ¬ v 275 ∨ v 444 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b17 : ¬ v 17 := u8x3 (d15958 v h) (neg2 b21) b430 (neg2 b3) (neg2 b20) (neg2 b44) (neg2 b379) b60
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b377 : ¬ v 377 := u12x6 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 b60 b508 (neg2 b10) b507 b476
  exact u2x2 h.g26.c2275 b377 b61

theorem d16344 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 509 ∨ ¬ v 275 ∨ v 444 ∨ v 8 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b44 : ¬ v 44 := u11x0 (d16343 v h) b33 b509 (neg2 b275) b444 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b378 : ¬ v 378 := u5x1 (d9908 v h) b60 b8 b426 b425
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b25 : v 25 := u8x0 (d15559 v h) b608 b580 b207 b610 b582 (neg2 b275) b206
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d16345 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ v 509 ∨ ¬ v 341 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16346 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 33 ∨ v 509 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b587 : ¬ v 587 := u3x0 h.g36.c3173 (neg2 b376) b42
  have b615 : ¬ v 615 := u3x0 h.g39.c3470 (neg2 b376) b42
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b76 : ¬ v 76 := u5x1 (d10410 v h) b41 b68 b69 b70
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b276 : ¬ v 276 := u2x0 h.g14.c1289 b76
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  exact u11x11 (d15697 v h) (neg2 b347) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276

theorem d16347 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 275 ∨ v 444 ∨ v 8 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b33 : v 33 := u11x0 (d16344 v h) b509 (neg2 b275) b444 b8 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b378 : ¬ v 378 := u13x0 (d16346 v h) (neg2 b33) b509 (neg2 b275) b8 (neg2 b21) (neg2 b341) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16348 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 299 ∨ ¬ v 275 ∨ v 414 ∨ v 8 ∨ v 323 ∨ ¬ v 21 ∨ v 426 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d16349 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 444 ∨ v 8 ∨ v 323 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b509 : v 509 := u10x0 (d16347 v h) (neg2 b275) b444 b8 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b378 : ¬ v 378 := u12x0 (d16348 v h) (neg2 b299) (neg2 b275) b414 b8 b323 (neg2 b21) b426 b68 b60 (neg2 b18) b69
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b172 : ¬ v 172 := u3x2 (d4088 v h) b378 b69
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16350 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 379 ∨ v 430 ∨ ¬ v 44 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  exact u8x8 (d15958 v h) (neg2 b21) b430 (neg2 b3) (neg2 b17) (neg2 b20) (neg2 b44) (neg2 b379) b60

theorem d16351 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 509 ∨ v 275 ∨ v 8 ∨ v 386 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b63 : ¬ v 63 := u7x3 (d16054 v h) b37 b614 b586 b34 (neg2 b281) b583
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b70 : ¬ v 70 := u7x0 (d16350 v h) (neg2 b379) b430 (neg2 b44) (neg2 b21) (neg2 b20) b60
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16352 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 75 ∨ v 275 ∨ v 8 ∨ v 386 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b378 : ¬ v 378 := u11x0 (d16351 v h) b509 b275 b8 b386 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b172 : ¬ v 172 := u3x2 (d4088 v h) b378 b69
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u8x8 (d13532 v h) b95 b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247

theorem d16353 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 10 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d16354 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 299 ∨ v 393 ∨ v 385 ∨ v 414 ∨ v 8 ∨ v 386 ∨ ¬ v 21 ∨ v 394 ∨ ¬ v 20 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b70 : ¬ v 70 := u3x0 (d16353 v h) (neg2 b10) (neg2 b21)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16355 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 8 ∨ v 323 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b75 : v 75 := u3x0 (d8150 v h) b374 b375
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b509 : v 509 := u11x0 (d16352 v h) (neg2 b75) b275 b8 b386 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b378 : ¬ v 378 := u13x0 (d16354 v h) (neg2 b299) b393 b385 b414 b8 b386 (neg2 b21) b394 (neg2 b20) b60 (neg2 b18) b69
  have b172 : ¬ v 172 := u3x2 (d4088 v h) b378 b69
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16356 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 323 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b275 : v 275 := u9x0 (d16355 v h) b8 b323 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b444 : v 444 := u10x1 (d16349 v h) (neg2 b275) b8 b323 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b17 : v 17 := u4x1 (d10471 v h) (neg2 b73) b68 b69
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  exact u8x8 (d15553 v h) (neg2 b63) (neg2 b20) (neg2 b36) b614 (neg2 b347) (neg2 b275) (neg2 b444) b33

theorem d16357 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 444 ∨ ¬ v 275 ∨ v 509 ∨ ¬ v 8 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b44 : ¬ v 44 := u11x0 (d16343 v h) b33 b509 (neg2 b275) b444 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16358 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 8 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d16359 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 373 ∨ ¬ v 378 ∨ v 375 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u5x1 (d10307 v h) (neg2 b376) b374 b375 b373
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16360 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b8 : v 8 := u8x0 (d16356 v h) b323 (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : v 509 := u11x3 (d16357 v h) (neg2 b378) b444 (neg2 b275) (neg2 b8) (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d16361 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 33 ∨ v 509 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 475 ∨ v 508 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16362 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 323 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b378 : v 378 := u8x0 (d16361 v h) (neg2 b33) b509 (neg2 b341) (neg2 b20) b475 b508 b69
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b275 : ¬ v 275 := u2x1 h.g26.c2329 (neg2 b449)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d16363 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 3 ∨ v 449 ∨ v 450 ∨ ¬ v 21 ∨ v 68 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u3x0 (d16353 v h) (neg2 b10) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  exact u4x4 (d9742 v h) b61 b449 b450 b17

theorem d16364 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 414 ∨ ¬ v 323 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b509 : v 509 := u10x0 (d16362 v h) (neg2 b323) (neg2 b21) (neg2 b341) (neg2 b20) b508 b68 (neg2 b376) (neg2 b18) b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : ¬ v 10 := u7x0 (d16363 v h) (neg2 b3) b449 b450 (neg2 b21) b68 b69
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b17 : v 17 := u4x1 (d10471 v h) (neg2 b73) b68 b69
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u8x8 (d15694 v h) b36 b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)

theorem d16365 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 393 ∨ v 385 ∨ v 414 ∨ v 8 ∨ ¬ v 299 ∨ ¬ v 21 ∨ v 394 ∨ ¬ v 20 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b386 : v 386 := u13x6 (d16354 v h) (neg2 b378) (neg2 b299) b393 b385 b414 b8 (neg2 b21) b394 (neg2 b20) b60 (neg2 b18) b69
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b70 : ¬ v 70 := u3x0 (d16353 v h) (neg2 b10) (neg2 b21)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d16366 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 509 ∨ v 477 ∨ v 475 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b172 : ¬ v 172 := u3x2 (d4088 v h) b378 b69
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16367 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b414 : v 414 := u11x1 (d16364 v h) (neg2 b275) (neg2 b323) (neg2 b21) (neg2 b341) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  exact u4x4 (d10402 v h) (neg2 b61) b68 b69 b70

theorem d16368 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 393 ∨ v 385 ∨ ¬ v 378 ∨ ¬ v 299 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  exact u13x13 (d16365 v h) (neg2 b378) b393 b385 b414 b8 (neg2 b299) (neg2 b21) b394 (neg2 b20) b68 b60 (neg2 b18) b69

theorem d16369 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b323 : v 323 := u7x0 (d16360 v h) (neg2 b21) b477 (neg2 b20) b60 b69 b476
  have b509 : v 509 := u10x0 (d16362 v h) (neg2 b323) (neg2 b21) (neg2 b341) (neg2 b20) b508 b68 (neg2 b376) (neg2 b18) b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b378 : v 378 := u6x0 (d16366 v h) (neg2 b509) b477 b475 b69 b476
  have b275 : ¬ v 275 := u10x0 (d16367 v h) (neg2 b323) (neg2 b21) (neg2 b341) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b8 : v 8 := u12x0 (d16368 v h) b393 b385 (neg2 b378) (neg2 b299) (neg2 b21) (neg2 b341) (neg2 b20) b68 b60 (neg2 b18) b69
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d16370 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 347 ∨ ¬ v 36 ∨ ¬ v 275 ∨ v 21 ∨ ¬ v 20 ∨ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b17 : ¬ v 17 := u8x6 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b376)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  exact u5x5 (d10345 v h) b21 (neg2 b347) b445 b443 b444

theorem d16371 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 509 ∨ ¬ v 275 ∨ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b70 : v 70 := u10x0 (d16370 v h) (neg2 b347) (neg2 b36) (neg2 b275) b21 (neg2 b20) b68 (neg2 b376) (neg2 b18) b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b63 : v 63 := u8x0 (d14870 v h) b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b575 : v 575 := u8x1 (d13752 v h) (neg2 b347) b21 b576 b19 b443 b444 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u4x4 (d11507 v h) b69 (neg2 b287) (neg2 b376) (neg2 b575)

theorem d16372 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  exact u5x5 (d10480 v h) (neg2 b275) b1 b570 b568 (neg2 b91)

theorem d16373 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 275 ∨ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : v 378 := u6x0 (d16372 v h) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b18) b69
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b8 : v 8 := u12x1 (d16371 v h) (neg2 b378) b509 (neg2 b275) b21 (neg2 b341) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b347 : ¬ v 347 := u10x1 (d16370 v h) b70 (neg2 b36) (neg2 b275) b21 (neg2 b20) b68 (neg2 b376) (neg2 b18) b69
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d16374 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 509 ∨ ¬ v 378 ∨ ¬ v 275 ∨ v 21 ∨ ¬ v 341 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  exact u2x2 h.g27.c2366 (neg2 b462) b53

theorem d16375 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u6x0 (d16369 v h) b477 (neg2 b20) b60 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b378 : v 378 := u6x0 (d16372 v h) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b18) b69
  have b509 : v 509 := u10x0 (d16373 v h) (neg2 b275) b21 (neg2 b341) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b8 : v 8 := u10x0 (d16374 v h) (neg2 b509) (neg2 b378) (neg2 b275) b21 (neg2 b341) b68 b60 (neg2 b18) b69
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b17 : ¬ v 17 := u10x8 (d13776 v h) (neg2 b33) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b93 : ¬ v 93 := u9x3 (d15606 v h) b17 (neg2 b275) b477 b443 b475 b576 b444 b476
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b172 : v 172 := u3x1 (d10780 v h) b173 b17
  have b19 : v 19 := u11x0 (d15173 v h) b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d16376 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 347 ∨ ¬ v 44 ∨ ¬ v 378 ∨ v 374 ∨ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : ¬ v 45 := u5x1 (d16062 v h) (neg2 b375) (neg2 b347) (neg2 b44) (neg2 b341)
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d16377 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b275 : ¬ v 275 := u6x0 (d16375 v h) b477 (neg2 b20) b60 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : ¬ v 21 := u6x0 (d16369 v h) b477 (neg2 b20) b60 b69 b476
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b70 : v 70 := u12x0 (d16376 v h) (neg2 b347) (neg2 b44) (neg2 b378) b374 b21 (neg2 b341) (neg2 b20) b68 (neg2 b376) (neg2 b18) b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b375 : ¬ v 375 := u3x1 (d9444 v h) (neg2 b70) (neg2 b413)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u11x1 (d16282 v h) (neg2 b17) b8 (neg2 b20) b508 b507 b475 (neg2 b378) b60 (neg2 b18) b476
  have b373 : v 373 := u7x1 (d16359 v h) b374 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b63 : v 63 := u8x0 (d14870 v h) b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b10 : v 10 := u11x3 (d13772 v h) (neg2 b347) b33 b34 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16378 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 63 ∨ v 19 ∨ ¬ v 93 ∨ v 507 ∨ v 21 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d16379 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 65 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 81 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u12x12 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)

theorem d16380 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 88 ∨ v 351 ∨ ¬ v 102 ∨ ¬ v 347 ∨ v 349 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u7x7 (d10094 v h) b37 (neg2 b88) b352 (neg2 b347) b349 b351 b348

theorem d16381 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 63 ∨ v 95 ∨ ¬ v 311 ∨ ¬ v 101 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 375 ∨ ¬ v 36 ∨ ¬ v 347 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 349 ∨ v 81 ∨ v 79 ∨ v 78 ∨ ¬ v 62 ∨ v 374 ∨ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b443 : v 443 := u8x5 (d13752 v h) (neg2 b347) b575 b21 b576 b19 b444 (neg2 b93)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b86 : ¬ v 86 := u6x2 (d10144 v h) b23 (neg2 b311) b548 b547 b550
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b37 : v 37 := u7x0 (d16380 v h) (neg2 b88) b351 (neg2 b102) (neg2 b347) b349 b348
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b31 : ¬ v 31 := u4x1 h.g5.c444 (neg2 b29) (neg2 b37) (neg2 b39)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b607 : v 607 := u6x5 (d10266 v h) b31 (neg2 b311) b610 b608 (neg2 b101)
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b26 : v 26 := u3x2 h.g38.c3388 (neg2 b607) (neg2 b376)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d16382 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 95 ∨ ¬ v 311 ∨ ¬ v 101 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 375 ∨ ¬ v 36 ∨ ¬ v 347 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 5 ∨ v 507 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 349 ∨ v 81 ∨ v 79 ∨ v 78 ∨ ¬ v 62 ∨ v 374 ∨ v 21 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b377 : ¬ v 377 := u28x0 (d16381 v h) (neg2 b63) b95 (neg2 b311) (neg2 b101) b189 (neg2 b29) (neg2 b6) (neg2 b102) b375 (neg2 b36) (neg2 b347) (neg2 b2) (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) b349 b81 b79 b78 (neg2 b62) b374 b21 (neg2 b341) (neg2 b20) (neg2 b376) (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b461 : v 461 := u5x3 (d9939 v h) (neg2 b63) b377 b21 b462
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u4x4 (d11507 v h) b69 (neg2 b287) (neg2 b376) (neg2 b575)

theorem d16383 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b275 : ¬ v 275 := u6x0 (d16375 v h) b477 (neg2 b20) b60 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : ¬ v 21 := u6x0 (d16369 v h) b477 (neg2 b20) b60 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b378 : ¬ v 378 := u8x0 (d16377 v h) b8 b509 b477 (neg2 b20) b60 b69 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b33 : ¬ v 33 := u8x1 (d16361 v h) b378 b509 (neg2 b341) (neg2 b20) b475 b508 b69
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b242 : ¬ v 242 := u2x1 h.g40.c3687 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b63 : ¬ v 63 := u30x0 (d16382 v h) b95 (neg2 b311) (neg2 b101) b189 (neg2 b29) (neg2 b6) (neg2 b102) b375 (neg2 b36) (neg2 b347) (neg2 b2) (neg2 b93) (neg2 b5) b507 (neg2 b17) (neg2 b3) b349 b81 b79 b78 (neg2 b62) b374 b21 (neg2 b341) (neg2 b20) b508 (neg2 b376) (neg2 b18) b69
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16384 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b275 : ¬ v 275 := u6x0 (d16375 v h) b477 (neg2 b20) b60 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : ¬ v 21 := u6x0 (d16369 v h) b477 (neg2 b20) b60 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b8 : v 8 := u7x0 (d16383 v h) b509 b477 (neg2 b20) b60 b69 b476
  have b70 : ¬ v 70 := u3x0 (d16358 v h) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b17 : ¬ v 17 := u8x6 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b376)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u11x0 (d15173 v h) b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d16385 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u6x0 (d16369 v h) b477 (neg2 b20) b60 b69 b476
  have b509 : v 509 := u6x0 (d16384 v h) b477 (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b378 : v 378 := u6x0 (d16366 v h) (neg2 b509) b477 b475 b69 b476
  have b275 : ¬ v 275 := u6x0 (d16375 v h) b477 (neg2 b20) b60 b69 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b615 : ¬ v 615 := u3x0 h.g39.c3471 (neg2 b377) b43
  have b559 : ¬ v 559 := u3x0 h.g33.c2877 (neg2 b377) b43
  have b96 : ¬ v 96 := u5x2 (d10227 v h) b43 (neg2 b335) b587 b588
  have b89 : ¬ v 89 := u5x2 (d10171 v h) b43 (neg2 b335) b559 b560
  have b103 : ¬ v 103 := u5x2 (d10284 v h) b43 (neg2 b335) b615 b616
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b73 : v 73 := u11x1 (d15173 v h) b19 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b37 : ¬ v 37 := u4x1 h.g6.c542 (neg2 b34) (neg2 b50) (neg2 b53)
  have b300 : ¬ v 300 := u3x0 h.g17.c1480 (neg2 b73) b21
  have b301 : v 301 := u6x2 (d10035 v h) b89 (neg2 b299) b300 b303 b304
  exact u3x3 h.g17.c1490 (neg2 b301) (neg2 b81) b37

theorem d16386 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b509 : v 509 := u6x0 (d16384 v h) b477 (neg2 b20) b60 b69 b476
  have b70 : v 70 := u6x0 (d16385 v h) b477 (neg2 b20) b60 b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16387 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 414 ∨ ¬ v 329 ∨ v 509 ∨ v 70 ∨ ¬ v 21 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b555 : ¬ v 555 := u2x0 h.g32.c2829 (neg2 b79)
  have b583 : ¬ v 583 := u2x0 h.g35.c3126 (neg2 b79)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b558 : ¬ v 558 := u3x0 h.g33.c2863 (neg2 b347) b37
  have b95 : ¬ v 95 := u6x3 (d10220 v h) b36 (neg2 b293) b586 b584 b583
  have b88 : ¬ v 88 := u6x5 (d10164 v h) b36 (neg2 b293) b558 b556 b555
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x0 h.g13.c1174 b88
  have b241 : v 241 := u4x3 (d10000 v h) b102 b243 b242
  have b173 : ¬ v 173 := u2x0 h.g41.c3886 (neg2 b241)
  have b172 : ¬ v 172 := u2x0 h.g41.c3878 (neg2 b241)
  exact u3x3 (d10780 v h) b173 b172 b17

theorem d16388 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ v 70 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b17 : v 17 := u12x0 (d16387 v h) (neg2 b414) (neg2 b329) b509 b70 (neg2 b21) (neg2 b293) (neg2 b20) b508 b68 (neg2 b18) b69
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b33 : ¬ v 33 := u11x1 (d16282 v h) (neg2 b17) b8 (neg2 b20) b508 b507 b475 (neg2 b378) b60 (neg2 b18) b476
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  exact u2x2 h.g29.c2580 (neg2 b513) b299

theorem d16389 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 10 ∨ ¬ v 8 ∨ v 509 ∨ v 70 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b287 : ¬ v 287 := u10x1 (d16245 v h) (neg2 b413) (neg2 b20) (neg2 b8) (neg2 b477) (neg2 b378) (neg2 b377) b59 (neg2 b376) (neg2 b18)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16390 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 70 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b8 : v 8 := u8x0 (d16388 v h) b509 b70 (neg2 b21) (neg2 b20) b60 b69 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b17 : v 17 := u12x0 (d16389 v h) b10 (neg2 b8) b509 b70 (neg2 b477) (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b602 : ¬ v 602 := u3x0 h.g37.c3334 (neg2 b347) b10
  have b92 : ¬ v 92 := u8x4 (d13685 v h) (neg2 b347) b10 b4 b572 b571 b411 b60
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b76 : ¬ v 76 := u5x1 (d10410 v h) b41 b68 b69 b70
  have b82 : ¬ v 82 := u6x0 (d9827 v h) b72 b163 b162 b42 b164
  exact u2x2 h.g14.c1279 b76 b82

theorem d16391 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 397 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 21 ∨ ¬ v 293 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  exact u3x3 h.g23.c2059 (neg2 b374) (neg2 b293) b7

theorem d16392 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b509 : v 509 := u7x0 (d16390 v h) b70 (neg2 b21) (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b555 : ¬ v 555 := u3x0 h.g32.c2835 (neg2 b376) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b426 : ¬ v 426 := u9x0 (d16391 v h) b397 (neg2 b379) (neg2 b378) b59 (neg2 b21) (neg2 b293) (neg2 b20) (neg2 b18)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b102 : ¬ v 102 := u10x0 (d14012 v h) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b558 : ¬ v 558 := u3x0 h.g33.c2860 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b85 : ¬ v 85 := u6x5 (d10139 v h) b10 (neg2 b299) b546 b544 b543
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b242 : ¬ v 242 := u2x0 h.g13.c1174 b88
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b241 : v 241 := u4x3 (d10000 v h) b102 b243 b242
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b136 : ¬ v 136 := u4x0 h.g41.c3796 (neg2 b241) (neg2 b414) (neg2 b509)
  exact u4x4 (d10389 v h) b2 b137 b136 b138

theorem d16393 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u6x0 (d16392 v h) (neg2 b21) (neg2 b20) b60 b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b241 : ¬ v 241 := u2x1 h.g40.c3686 (neg2 b70)
  have b242 : ¬ v 242 := u2x1 h.g40.c3687 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b62 : v 62 := u11x6 (d13741 v h) (neg2 b21) (neg2 b29) (neg2 b102) b508 (neg2 b36) (neg2 b3) (neg2 b18) (neg2 b20) (neg2 b17) b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b610 : v 610 := u6x2 (d10264 v h) b28 (neg2 b293) b608 (neg2 b101) b607
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b87 : ¬ v 87 := u7x1 (d10029 v h) b28 b298 b295 (neg2 b293) b297 b294
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d16394 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 426 ∨ v 509 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 377 ∨ v 63 ∨ v 21 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b19 : v 19 := u11x0 (d15173 v h) b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u2x2 h.g30.c2603 (neg2 b521) (neg2 b287)

theorem d16395 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ v 70 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u5x0 (d16393 v h) (neg2 b20) b60 b69 b476
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b73 : v 73 := u12x0 (d16394 v h) (neg2 b426) b509 b576 b548 b444 (neg2 b377) b63 b21 (neg2 b20) b508 (neg2 b18)
  have b17 : v 17 := u4x1 (d10471 v h) (neg2 b73) b68 b69
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b33 : ¬ v 33 := u11x1 (d16282 v h) (neg2 b17) b8 (neg2 b20) b508 b507 b475 (neg2 b378) b60 (neg2 b18) b476
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g29.c2580 (neg2 b513) b299

theorem d16396 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 8 ∨ v 509 ∨ v 70 ∨ v 21 ∨ v 393 ∨ ¬ v 20 ∨ v 508 ∨ v 68 ∨ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b19 : v 19 := u11x0 (d15173 v h) b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b7 : ¬ v 7 := u5x2 (d16337 v h) (neg2 b347) (neg2 b414) (neg2 b375) (neg2 b8)
  have b52 : ¬ v 52 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b51)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d16397 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 70 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u5x0 (d16393 v h) (neg2 b20) b60 b69 b476
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b8 : v 8 := u7x0 (d16395 v h) b509 b70 (neg2 b20) b60 b69 b476
  have b17 : v 17 := u12x0 (d16396 v h) (neg2 b8) b509 b70 b21 b393 (neg2 b20) b508 b68 b60 (neg2 b18) b69
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b36 : ¬ v 36 := u8x3 (d14870 v h) b63 b444 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b7 : v 7 := u9x4 (d13513 v h) b508 b33 b36 (neg2 b378) b476 b475 b507 b59
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b10 : v 10 := u7x4 (d15182 v h) b2 b508 (neg2 b379) b60 b33 b373
  exact u11x11 (d15571 v h) (neg2 b20) (neg2 b8) (neg2 b374) b444 (neg2 b477) (neg2 b377) b443 b60 b508 (neg2 b10) b33

theorem d16398 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u5x0 (d16393 v h) (neg2 b20) b60 b69 b476
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b509 : v 509 := u6x0 (d16397 v h) b70 (neg2 b20) b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b17 : ¬ v 17 := u8x6 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b376)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b19 : v 19 := u11x0 (d15173 v h) b73 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b52 : ¬ v 52 := u4x2 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b53)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d16399 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 34 ∨ v 567 ∨ v 7 ∨ ¬ v 6 ∨ v 571 ∨ ¬ v 92 ∨ ¬ v 5 ∨ v 8 ∨ v 507 ∨ ¬ v 91 ∨ ¬ v 293 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b378 : ¬ v 378 := u5x1 (d9908 v h) b60 b8 b426 b425
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b570 : v 570 := u6x2 (d10185 v h) b7 (neg2 b293) b567 b568 (neg2 b91)
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b9 : v 9 := u3x2 h.g34.c2996 (neg2 b570) (neg2 b347)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16400 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 299 ∨ ¬ v 36 ∨ v 19 ∨ ¬ v 93 ∨ v 8 ∨ v 507 ∨ ¬ v 17 ∨ ¬ v 138 ∨ v 21 ∨ v 425 ∨ ¬ v 20 ∨ v 508 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b63 : v 63 := u8x0 (d14870 v h) b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b53 : ¬ v 53 := u4x3 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  exact u5x5 (d9939 v h) (neg2 b63) b377 b21 b461 b462

theorem d16402 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 88 ∨ v 301 ∨ v 300 ∨ ¬ v 299 ∨ v 303 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  exact u7x7 (d10041 v h) b37 (neg2 b88) (neg2 b299) b301 b300 b303 b304

theorem d16403 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 80 ∨ v 7 ∨ ¬ v 6 ∨ v 94 ∨ ¬ v 5 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d16404 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 87 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 101 ∨ v 345 ∨ v 297 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  exact u12x12 (d6618 v h) (neg2 b87) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476

theorem d16405 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b477 : v 477 := u5x0 (d16386 v h) (neg2 b20) b60 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b21 : ¬ v 21 := u5x0 (d16393 v h) (neg2 b20) b60 b69 b476
  have b70 : v 70 := u5x0 (d16398 v h) (neg2 b20) b60 b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b241 : ¬ v 241 := u2x1 h.g40.c3686 (neg2 b70)
  have b242 : ¬ v 242 := u2x1 h.g40.c3687 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b507 : ¬ v 507 := u4x2 (d12169 v h) (neg2 b70) b475 b206
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b509 : v 509 := u14x0 (d16399 v h) b34 b567 b7 (neg2 b6) b571 (neg2 b92) (neg2 b5) b8 b507 (neg2 b91) (neg2 b293) b508 b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b378 : ¬ v 378 := u15x0 (d16400 v h) (neg2 b299) (neg2 b36) b19 (neg2 b93) b8 b507 (neg2 b17) (neg2 b138) b21 b425 (neg2 b20) b508 b60 (neg2 b18)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b87 : v 87 := u9x0 (d16403 v h) (neg2 b72) (neg2 b57) b80 b7 (neg2 b6) b94 (neg2 b5) b8
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b88 : ¬ v 88 := u7x1 (d16402 v h) b37 b301 b300 (neg2 b299) b303 (neg2 b102)
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b31 : v 31 := u6x1 (d10108 v h) (neg2 b87) b364 (neg2 b359) b361 b360
  have b53 : v 53 := u7x0 (d10039 v h) (neg2 b90) (neg2 b299) b301 b300 b303 b304
  have b65 : ¬ v 65 := u10x1 (d16379 v h) b88 b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b52 : ¬ v 52 := u4x2 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g6.c500 (neg2 b29) (neg2 b31) (neg2 b53)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b564 : ¬ v 564 := u3x0 h.g33.c2929 (neg2 b62) b52
  have b563 : ¬ v 563 := u3x0 h.g33.c2922 (neg2 b381) b55
  exact u5x5 (d10176 v h) b52 (neg2 b293) (neg2 b90) b564 b563

theorem d16406 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 79 ∨ v 17 ∨ v 509 ∨ v 8 ∨ v 373 ∨ v 61 ∨ ¬ v 378 ∨ v 20 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  exact u2x2 h.g26.c2330 (neg2 b449) b41

theorem d16407 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 507 ∨ v 509 ∨ v 8 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b341 : ¬ v 341 := u11x0 (d16406 v h) (neg2 b79) b17 b509 b8 b373 b61 (neg2 b378) b20 b508 b60
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b93 : ¬ v 93 := u11x10 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b172 : v 172 := u3x1 (d10780 v h) b173 b17
  have b86 : ¬ v 86 := u8x1 (d16203 v h) b548 b20 (neg2 b414) b444 (neg2 b293) b547 b443
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d16408 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 509 ∨ ¬ v 21 ∨ v 8 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b17 : v 17 := u8x0 (d16407 v h) b507 b509 b8 b70 b60 b69 b476
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16409 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 68 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b17 : ¬ v 17 := u4x3 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b376)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  exact u4x4 (d10471 v h) (neg2 b73) b17 b68 b69

theorem d16410 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 2 ∨ v 375 ∨ ¬ v 413 ∨ v 394 ∨ ¬ v 17 ∨ ¬ v 347 ∨ v 21 ∨ v 8 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 377 ∨ v 63 ∨ v 62 ∨ ¬ v 378 ∨ v 59 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u10x0 (d13736 v h) (neg2 b2) b8 (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) b60
  have b75 : ¬ v 75 := u10x9 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b21 b444 b19
  have b33 : v 33 := u11x1 (d13480 v h) b27 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  exact u4x4 (d9132 v h) b75 (neg2 b3) (neg2 b33) (neg2 b17)

theorem d16411 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 375 ∨ ¬ v 44 ∨ ¬ v 413 ∨ ¬ v 36 ∨ v 394 ∨ ¬ v 45 ∨ ¬ v 17 ∨ ¬ v 347 ∨ v 21 ∨ v 8 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 377 ∨ v 63 ∨ v 62 ∨ ¬ v 378 ∨ v 59 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b7 : v 7 := u20x0 (d16410 v h) (neg2 b2) b375 (neg2 b413) b394 (neg2 b17) (neg2 b347) b21 b8 b576 b548 b444 (neg2 b377) b63 b62 (neg2 b378) b59 b20 b60 (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d16412 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 8 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b21 : ¬ v 21 := u8x2 (d16408 v h) b507 b509 b8 b70 b60 b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b17 : v 17 := u8x0 (d16407 v h) b507 b509 b8 b70 b60 b69 b476
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b375 : ¬ v 375 := u5x0 (d16062 v h) (neg2 b45) (neg2 b347) (neg2 b44) (neg2 b341)
  have b2 : ¬ v 2 := u22x0 (d16411 v h) b375 (neg2 b44) (neg2 b413) (neg2 b36) b394 (neg2 b45) (neg2 b17) (neg2 b347) b21 b8 b576 b548 b444 (neg2 b377) b63 b62 (neg2 b378) b59 b20 b60 (neg2 b18)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  exact u3x3 h.g23.c2057 (neg2 b374) (neg2 b281) b2

theorem d16413 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 17 ∨ v 576 ∨ v 548 ∨ v 444 ∨ v 443 ∨ v 547 ∨ v 575 ∨ v 20 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u9x2 (d5984 v h) b20 b475 b576 b444 b476 b443 b575 b19
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10780 v h) b173 b172 b17

theorem d16414 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 19 ∨ ¬ v 509 ∨ v 8 ∨ v 444 ∨ ¬ v 378 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  exact u4x4 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d16415 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 509 ∨ v 8 ∨ ¬ v 379 ∨ v 444 ∨ ¬ v 377 ∨ v 62 ∨ ¬ v 378 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b341 : ¬ v 341 := u9x0 (d16414 v h) (neg2 b19) (neg2 b509) b8 b444 (neg2 b378) b20 b60 (neg2 b18)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d16416 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 8 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u6x0 (d16412 v h) b8 b70 b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b19 : ¬ v 19 := u12x0 (d16415 v h) (neg2 b21) (neg2 b509) b8 (neg2 b379) b444 (neg2 b377) b62 (neg2 b378) b20 b60 (neg2 b18)
  have b93 : ¬ v 93 := u9x2 (d5984 v h) b20 b475 b576 b444 b476 b443 b575 b19
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b17 : v 17 := u11x1 (d16413 v h) b19 b576 b548 b444 b443 b547 b575 b20 b475 b476
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  have b137 : ¬ v 137 := u3x0 (d10325 v h) b172 b173
  have b6 : v 6 := u3x0 (d10332 v h) b172 b173
  have b5 : v 5 := u3x0 (d10333 v h) b172 b173
  have b75 : ¬ v 75 := u3x0 (d10334 v h) b172 b173
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b72 : v 72 := u4x0 (d10380 v h) b137 b136 b138
  have b2 : v 2 := u4x0 (d10389 v h) b137 b136 b138
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b347 : ¬ v 347 := u2x1 h.g28.c2491 (neg2 b494)
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  exact u10x10 (d11706 v h) (neg2 b35) (neg2 b81) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)

theorem d16417 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 52 ∨ v 393 ∨ ¬ v 53 ∨ ¬ v 299 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d16418 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u6x0 (d16412 v h) b8 b70 b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b21 : ¬ v 21 := u6x0 (d16416 v h) b8 b70 b60 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b86 : ¬ v 86 := u8x1 (d16203 v h) b548 b20 (neg2 b414) b444 (neg2 b293) b547 b443
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b323 : v 323 := u8x0 (d16417 v h) (neg2 b52) b393 (neg2 b53) (neg2 b299) (neg2 b379) (neg2 b378) b59
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u8x6 (d13505 v h) b544 b8 (neg2 b378) b476 b475 b4 b60
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b93 : ¬ v 93 := u9x2 (d5984 v h) b20 b475 b576 b444 b476 b443 b575 b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b92 : ¬ v 92 := u6x5 (d10193 v h) b8 (neg2 b293) b574 b572 b571
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b75 : ¬ v 75 := u8x5 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b378) b20
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  have b5 : v 5 := u3x0 (d10333 v h) b172 b173
  have b33 : ¬ v 33 := u4x2 (d9132 v h) b75 (neg2 b3) (neg2 b17)
  have b2 : v 2 := u4x0 (d10389 v h) b137 b136 b138
  have b27 : ¬ v 27 := u10x0 (d13736 v h) (neg2 b2) b8 (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) b60
  exact u11x11 (d13480 v h) b27 b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)

theorem d16419 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 347 ∨ v 444 ∨ ¬ v 377 ∨ v 443 ∨ v 62 ∨ v 20 ∨ v 475 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b490 : v 490 := u5x2 (d9956 v h) b62 (neg2 b377) b27 b489
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16420 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 79 ∨ v 17 ∨ v 509 ∨ ¬ v 8 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 381 ∨ v 548 ∨ v 444 ∨ ¬ v 378 ∨ v 59 ∨ v 507 ∨ v 20 ∨ v 475 ∨ v 508 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b93 : ¬ v 93 := u11x10 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b172 : v 172 := u3x1 (d10780 v h) b173 b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b374 : v 374 := u4x1 (d10299 v h) (neg2 b79) b375 b373
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b414 : ¬ v 414 := u8x3 (d16203 v h) b548 (neg2 b86) b20 b444 (neg2 b293) b547 b443
  have b413 : ¬ v 413 := u18x0 (d16250 v h) (neg2 b7) (neg2 b374) b406 b20 b508 (neg2 b8) b444 (neg2 b477) b579 b507 (neg2 b379) b443 (neg2 b378) (neg2 b381) b59 (neg2 b376) (neg2 b18)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d16421 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 509 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b8 : v 8 := u5x0 (d16418 v h) b70 b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b19 : v 19 := u11x0 (d16413 v h) b17 b576 b548 b444 b443 b547 b575 b20 b475 b476
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b477 : ¬ v 477 := u19x0 (d16420 v h) (neg2 b79) b17 b509 (neg2 b8) (neg2 b379) b576 (neg2 b381) b548 b444 (neg2 b378) b59 b507 b20 b475 b508 b60 (neg2 b18) b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b21 : ¬ v 21 := u13x1 (d16419 v h) b477 (neg2 b19) (neg2 b347) b444 (neg2 b377) b443 b62 b20 b475 (neg2 b376) (neg2 b18) b476
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u5x0 (d16062 v h) (neg2 b45) (neg2 b347) (neg2 b44) (neg2 b341)
  exact u4x4 (d10299 v h) (neg2 b79) b374 b375 b373

theorem d16422 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 17 ∨ v 494 ∨ ¬ v 379 ∨ v 444 ∨ v 443 ∨ v 62 ∨ v 20 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b293 : v 293 := u2x1 h.g28.c2487 (neg2 b493)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16423 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u5x0 (d16418 v h) b70 b60 b69 b476
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b17 : v 17 := u6x0 (d16421 v h) b509 b70 b60 b69 b476
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b21 : ¬ v 21 := u10x0 (d16422 v h) (neg2 b17) b494 (neg2 b379) b444 b443 b62 b20 (neg2 b376) (neg2 b18)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b10 : ¬ v 10 := u9x2 (d12741 v h) b61 b21 (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b375 : ¬ v 375 := u5x0 (d16062 v h) (neg2 b45) (neg2 b347) (neg2 b44) (neg2 b341)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b555 : ¬ v 555 := u3x0 h.g32.c2838 (neg2 b379) b37
  have b558 : ¬ v 558 := u3x0 h.g33.c2863 (neg2 b347) b37
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b88 : ¬ v 88 := u6x5 (d10160 v h) b35 (neg2 b287) b558 b556 b555
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x0 h.g13.c1174 b88
  have b52 : ¬ v 52 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b51)
  have b241 : v 241 := u4x3 (d10000 v h) b102 b243 b242
  have b173 : ¬ v 173 := u2x0 h.g41.c3886 (neg2 b241)
  have b137 : ¬ v 137 := u2x0 h.g41.c3798 (neg2 b241)
  have b81 : v 81 := u2x1 h.g13.c1166 (neg2 b241)
  have b172 : ¬ v 172 := u2x0 h.g41.c3878 (neg2 b241)
  have b138 : ¬ v 138 := u2x0 h.g41.c3806 (neg2 b241)
  have b206 : v 206 := u2x1 (d10445 v h) (neg2 b241)
  have b374 : v 374 := u4x1 (d10300 v h) (neg2 b81) b375 b373
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  have b5 : v 5 := u3x0 (d10333 v h) b172 b173
  have b83 : ¬ v 83 := u3x1 h.g12.c1035 (neg2 b206) b52
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  exact u5x5 (d10394 v h) b50 (neg2 b77) b137 b136 b138

theorem d16424 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 206 ∨ ¬ v 19 ∨ v 17 ∨ ¬ v 509 ∨ v 548 ∨ v 444 ∨ v 443 ∨ v 547 ∨ v 20 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b305 : ¬ v 305 := u4x3 (d10672 v h) (neg2 b509) (neg2 b19) (neg2 b445)
  have b86 : ¬ v 86 := u5x1 (d10143 v h) b305 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  exact u7x7 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b207 b206

theorem d16425 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 7 ∨ v 375 ∨ v 422 ∨ ¬ v 52 ∨ ¬ v 29 ∨ ¬ v 477 ∨ v 411 ∨ ¬ v 19 ∨ v 429 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 373 ∨ v 507 ∨ v 508 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u11x11 (d16266 v h) b10 (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b373 b60

theorem d16426 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b509 : v 509 := u5x0 (d16423 v h) b70 b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b19 : v 19 := u11x0 (d16413 v h) b17 b576 b548 b444 b443 b547 b575 b20 b475 b476
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b477 : v 477 := u12x0 (d16424 v h) b206 (neg2 b19) b17 (neg2 b509) b548 b444 b443 b547 b20 b475 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u4x1 (d10299 v h) (neg2 b79) b375 b373
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : ¬ v 21 := u17x0 (d16425 v h) (neg2 b7) b375 b422 (neg2 b52) (neg2 b29) (neg2 b477) b411 (neg2 b19) b429 (neg2 b379) (neg2 b377) b373 b507 b508 b60 (neg2 b18)
  exact u14x14 (d16218 v h) b21 (neg2 b275) (neg2 b7) b375 b508 b20 (neg2 b52) b444 (neg2 b477) b507 (neg2 b379) b443 b373 b60

theorem d16427 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 379 ∨ v 444 ∨ v 443 ∨ v 62 ∨ v 20 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b494 : v 494 := u10x2 (d16422 v h) (neg2 b21) (neg2 b17) (neg2 b379) b444 b443 b62 b20 (neg2 b376) (neg2 b18)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16428 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b8 : v 8 := u5x0 (d16418 v h) b70 b60 b69 b476
  have b509 : v 509 := u5x0 (d16423 v h) b70 b60 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b17 : v 17 := u5x0 (d16426 v h) b70 b60 b69 b476
  have b21 : ¬ v 21 := u9x0 (d16427 v h) (neg2 b17) (neg2 b18) (neg2 b379) b444 b443 b62 b20 (neg2 b376)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b347 : ¬ v 347 := u2x1 h.g27.c2365 (neg2 b462)
  have b335 : v 335 := u2x1 h.g27.c2364 (neg2 b462)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b323 : v 323 := u8x0 (d16417 v h) (neg2 b52) b393 (neg2 b53) (neg2 b299) (neg2 b379) (neg2 b378) b59
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  have b413 : ¬ v 413 := u16x0 (d16254 v h) (neg2 b323) b20 b508 (neg2 b8) b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) b59 (neg2 b376) (neg2 b18) b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b34 : v 34 := u7x3 (d13506 v h) b347 b33 b63 (neg2 b17) (neg2 b18) (neg2 b376)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d16429 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 62 ∨ v 443 ∨ v 575 ∨ ¬ v 29 ∨ v 19 ∨ ¬ v 93 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b444 : v 444 := u9x1 (d13502 v h) (neg2 b29) b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b341 : v 341 := u7x4 (d16176 v h) b62 b25 b26 (neg2 b17) (neg2 b376) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  exact u3x3 h.g35.c3077 (neg2 b578) (neg2 b341) b20

theorem d16430 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 517 ∨ v 521 ∨ ¬ v 377 ∨ v 63 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inl z))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d16431 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 444 ∨ v 62 ∨ v 443 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  exact u9x9 (d14368 v h) b26 b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)

theorem d16432 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 93 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 138 ∨ ¬ v 3 ∨ v 20 ∨ v 475 ∨ v 60 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b62 : ¬ v 62 := u8x6 (d9531 v h) b20 (neg2 b93) b575 b476 b475 b19 b443
  have b21 : ¬ v 21 := u11x0 (d16429 v h) b62 b443 b575 (neg2 b29) b19 (neg2 b93) (neg2 b17) b20 (neg2 b376) (neg2 b18)
  have b444 : ¬ v 444 := u13x0 (d13616 v h) (neg2 b138) (neg2 b378) b21 (neg2 b2) (neg2 b3) (neg2 b18) (neg2 b29) (neg2 b36) b20 (neg2 b5) (neg2 b6) b60
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b27 : ¬ v 27 := u12x0 (d16431 v h) b444 b62 b443 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b20 (neg2 b376) (neg2 b18)
  have b33 : v 33 := u11x1 (d13480 v h) b27 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  exact u12x12 (d16430 v h) (neg2 b33) b517 b521 (neg2 b377) b63 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) (neg2 b376) (neg2 b18)

theorem d16433 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 351 ∨ v 337 ∨ v 289 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 101 ∨ ¬ v 6 ∨ v 253 ∨ ¬ v 102 ∨ ¬ v 2 ∨ v 94 ∨ v 291 ∨ v 339 ∨ ¬ v 93 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 207 ∨ ¬ v 91 ∨ v 20 ∨ v 475 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b377 : ¬ v 377 := u8x2 (d14333 v h) b19 b476 (neg2 b62) b20 b475 b443 (neg2 b93)
  have b575 : v 575 := u8x2 (d9531 v h) b20 (neg2 b93) b476 b475 b19 (neg2 b62) b443
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : ¬ v 27 := u20x0 (d11503 v h) b351 (neg2 b29) b208 b443 (neg2 b102) b253 b258 b223 b291 b339 (neg2 b2) (neg2 b6) b207 (neg2 b91) (neg2 b5) (neg2 b61) (neg2 b3) (neg2 b376) (neg2 b575)
  have b8 : ¬ v 8 := u9x1 (d9547 v h) b20 (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  exact u9x9 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)

theorem d16434 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 574 ∨ v 509 ∨ v 572 ∨ ¬ v 63 ∨ v 26 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 78 ∨ v 80 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 297 ∨ v 345 ∨ v 571 ∨ ¬ v 102 ∨ v 94 ∨ ¬ v 92 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 507 ∨ v 20 ∨ v 475 ∨ v 508 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b293 : ¬ v 293 := u6x1 (d10193 v h) b8 b574 b572 b571 (neg2 b92)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b39 : ¬ v 39 := u4x3 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36)
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d16435 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 36 ∨ ¬ v 101 ∨ ¬ v 6 ∨ v 297 ∨ v 345 ∨ ¬ v 2 ∨ v 94 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 20 ∨ v 475 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b87 : ¬ v 87 := u11x1 (d16404 v h) b28 b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  exact u10x10 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d16436 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 349 ∨ v 337 ∨ v 301 ∨ v 289 ∨ v 81 ∨ v 58 ∨ v 78 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 70 ∨ v 507 ∨ v 20 ∨ v 475 ∨ v 508 ∨ ¬ v 376 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b241 : ¬ v 241 := u2x1 h.g40.c3686 (neg2 b70)
  have b242 : ¬ v 242 := u2x1 h.g40.c3687 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b443 : v 443 := u27x0 (d16433 v h) b351 b337 b289 b80 (neg2 b62) (neg2 b36) (neg2 b29) (neg2 b101) (neg2 b6) b253 (neg2 b102) (neg2 b2) b94 b291 b339 (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) b207 (neg2 b91) b20 b475 (neg2 b376) (neg2 b18) b476
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : ¬ v 39 := u4x3 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36)
  have b84 : ¬ v 84 := u10x9 (d15028 v h) (neg2 b63) b9 b508 b304 b352 b351 b303 (neg2 b62) b507
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b95 : v 95 := u10x2 (d16379 v h) b88 (neg2 b65) (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b34 : v 34 := u3x2 h.g9.c771 (neg2 b138) (neg2 b95)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d16437 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u4x0 (d16339 v h) b60 b69 b476
  have b508 : ¬ v 508 := u4x0 (d16340 v h) b60 b69 b476
  have b475 : ¬ v 475 := u5x0 (d16342 v h) b68 (neg2 b376) (neg2 b18) b69
  have b20 : ¬ v 20 := u4x0 (d16405 v h) b60 b69 b476
  have b507 : ¬ v 507 := u5x0 (d16409 v h) b68 (neg2 b376) (neg2 b18) b69
  have b70 : v 70 := u4x0 (d16428 v h) b60 b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b206 : ¬ v 206 := u2x1 h.g40.c3646 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b241 : ¬ v 241 := u2x1 h.g40.c3686 (neg2 b70)
  have b242 : ¬ v 242 := u2x1 h.g40.c3687 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b378 : ¬ v 378 := u15x0 (d16432 v h) (neg2 b36) (neg2 b29) (neg2 b6) (neg2 b2) (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b138) (neg2 b3) b20 b475 b60 (neg2 b18) b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b443 : v 443 := u27x0 (d16433 v h) b351 b337 b289 b80 (neg2 b62) (neg2 b36) (neg2 b29) (neg2 b101) (neg2 b6) b253 (neg2 b102) (neg2 b2) b94 b291 b339 (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) b207 (neg2 b91) b20 b475 (neg2 b376) (neg2 b18) b476
  have b88 : ¬ v 88 := u12x0 (d6878 v h) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b95 : v 95 := u10x2 (d16379 v h) b88 (neg2 b65) (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b34 : v 34 := u3x2 h.g9.c771 (neg2 b138) (neg2 b95)
  exact u4x4 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91) (neg2 b35)

theorem d16438 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b52 : ¬ v 52 := u7x0 (d16276 v h) b275 (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b50 : ¬ v 50 := u7x1 (d16108 v h) (neg2 b21) (neg2 b7) b397 (neg2 b20) (neg2 b68) (neg2 b18)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  exact u2x2 h.g23.c2081 (neg2 b386) b50

theorem d16440 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 63 ∨ ¬ v 19 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  exact u4x4 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d16441 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 173 ∨ ¬ v 63 ∨ ¬ v 347 ∨ ¬ v 25 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 61 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b299 : ¬ v 299 := u7x2 (d15375 v h) b37 (neg2 b63) b614 b586 (neg2 b75) b583
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16442 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 347 ∨ ¬ v 25 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 61 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b173 : v 173 := u7x0 (d16440 v h) (neg2 b63) (neg2 b19) (neg2 b444) (neg2 b21) (neg2 b68) (neg2 b60)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b29 : ¬ v 29 := u13x0 (d16441 v h) (neg2 b173) (neg2 b63) (neg2 b347) (neg2 b25) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b21) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b293 : v 293 := u2x1 h.g28.c2487 (neg2 b493)
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : v 28 := u6x0 (d10208 v h) (neg2 b293) b582 b579 (neg2 b94) b580
  exact u4x4 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27) (neg2 b28)

theorem d16443 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 19 ∨ ¬ v 444 ∨ ¬ v 275 ∨ v 550 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b548 : v 548 := u5x3 (d10477 v h) (neg2 b275) b17 (neg2 b86) b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16444 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 347 ∨ ¬ v 25 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b63 : ¬ v 63 := u12x0 (d16442 v h) (neg2 b347) (neg2 b25) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b444) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b299 : v 299 := u11x7 (d15759 v h) (neg2 b19) b578 b550 b63 (neg2 b275) b17 (neg2 b36) (neg2 b20) (neg2 b68) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d16445 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 62 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b63 : ¬ v 63 := u12x0 (d16442 v h) (neg2 b347) (neg2 b25) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b444) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b29 : ¬ v 29 := u10x0 (d16444 v h) (neg2 b347) (neg2 b25) (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b299 : ¬ v 299 := u2x1 h.g28.c2488 (neg2 b493)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b36 : ¬ v 36 := u11x6 (d15759 v h) (neg2 b19) b578 b550 b63 (neg2 b275) b17 b299 (neg2 b20) (neg2 b68) (neg2 b444)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  exact u5x5 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26 b486

theorem d16446 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 347 ∨ ¬ v 19 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d16447 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 509 ∨ ¬ v 25 ∨ ¬ v 173 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 61 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b347 : ¬ v 347 := u12x1 (d16442 v h) (neg2 b63) (neg2 b25) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b444) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b36 : ¬ v 36 := u8x0 (d16446 v h) b347 (neg2 b19) (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : ¬ v 29 := u4x3 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : v 582 := u6x2 (d10214 v h) (neg2 b299) b29 b579 (neg2 b94) b580
  exact u3x3 h.g35.c3118 (neg2 b582) (neg2 b341) b28

theorem d16448 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 25 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b347 : ¬ v 347 := u10x1 (d16444 v h) (neg2 b29) (neg2 b25) (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b36 : ¬ v 36 := u8x0 (d16446 v h) b347 (neg2 b19) (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10313 v h) b36 b208 b207 b206

theorem d16449 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b509 : v 509 := u10x0 (d16445 v h) b62 (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b378) (neg2 b60) (neg2 b18)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b29 : ¬ v 29 := u9x0 (d16448 v h) (neg2 b25) (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b347 : ¬ v 347 := u2x1 h.g28.c2491 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b36 : ¬ v 36 := u8x0 (d16446 v h) b347 (neg2 b19) (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b53)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b502 : ¬ v 502 := u2x0 h.g29.c2514 b55
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  exact u5x5 (d9969 v h) (neg2 b65) (neg2 b381) b502 b31 b501

theorem d16450 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ ¬ v 323 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b477 : v 477 := u4x2 (d10446 v h) b25 (neg2 b323) b476
  exact u3x3 h.g28.c2435 (neg2 b477) (neg2 b275) b25

theorem d16451 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b62 : v 62 := u9x0 (d16449 v h) (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b378) (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b29 : ¬ v 29 := u9x0 (d16448 v h) (neg2 b25) (neg2 b275) (neg2 b21) b17 (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b63 : v 63 := u7x3 (d5674 v h) b507 b580 b31 b476 (neg2 b94) b29
  have b347 : ¬ v 347 := u12x1 (d16442 v h) (neg2 b63) (neg2 b25) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b444) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b509 : ¬ v 509 := u13x1 (d16447 v h) (neg2 b63) (neg2 b25) (neg2 b173) (neg2 b19) (neg2 b33) (neg2 b61) (neg2 b444) (neg2 b21) (neg2 b20) (neg2 b68) b69 b476
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d16452 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 548 ∨ ¬ v 86 ∨ v 19 ∨ v 444 ∨ v 17 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d16453 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 86 ∨ v 19 ∨ v 444 ∨ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 373 ∨ ¬ v 378 ∨ ¬ v 75 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u8x2 (d16234 v h) b17 b19 b576 b548 (neg2 b323) (neg2 b75) (neg2 b58)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d16454 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 51 ∨ ¬ v 27 ∨ v 393 ∨ v 385 ∨ v 389 ∨ v 173 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b8 : v 8 := u3x2 h.g12.c1038 (neg2 b207) (neg2 b85)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b2 : ¬ v 2 := u12x0 (d16235 v h) (neg2 b6) (neg2 b27) b389 (neg2 b26) (neg2 b20) (neg2 b8) b393 (neg2 b378) (neg2 b377) b59 (neg2 b18)
  have b50 : ¬ v 50 := u4x2 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b51)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  exact u2x2 h.g23.c2081 (neg2 b386) b50

theorem d16455 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 25 ∨ ¬ v 33 ∨ ¬ v 9 ∨ v 385 ∨ v 299 ∨ v 509 ∨ ¬ v 29 ∨ v 63 ∨ v 62 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b26 : v 26 := u7x1 (d16192 v h) b62 b25 (neg2 b34) (neg2 b33) b341 (neg2 b376)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  exact u5x5 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386 b2

theorem d16456 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 29 ∨ v 173 ∨ v 19 ∨ v 61 ∨ v 62 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u12x0 (d16453 v h) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b25 : ¬ v 25 := u4x0 h.g5.c452 (neg2 b29) (neg2 b41) (neg2 b45)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b477 : v 477 := u4x2 (d10446 v h) b25 (neg2 b323) b476
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b36 : v 36 := u16x0 (d16455 v h) b25 (neg2 b33) (neg2 b9) b385 b299 b509 (neg2 b29) b63 b62 (neg2 b20) b507 (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u9x5 (d15692 v h) b34 b614 b586 b612 b584 b583 b242 b241
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b12 : v 12 := u5x2 (d9917 v h) (neg2 b64) (neg2 b380) b434 b433
  have b4 : ¬ v 4 := u4x0 h.g3.c288 (neg2 b6) (neg2 b50) (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d16457 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 465 ∨ ¬ v 341 ∨ v 37 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 64 ∨ v 526 ∨ v 518 ∨ ¬ v 299 ∨ v 63 ∨ v 61 ∨ ¬ v 20 ∨ v 583 ∨ ¬ v 376 ∨ ¬ v 380 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b38 : v 38 := u9x1 (d15712 v h) (neg2 b64) b614 b586 (neg2 b299) b37 b583 b242 b241
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b54 : ¬ v 54 := u4x3 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b49)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b34 : v 34 := u5x2 (d9977 v h) (neg2 b60) (neg2 b376) b517 b518
  have b22 : v 22 := u5x2 (d9940 v h) b61 (neg2 b380) b466 b465
  exact u4x4 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d16458 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 173 ∨ v 19 ∨ v 61 ∨ v 62 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u12x0 (d16453 v h) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b509 : v 509 := u12x0 (d16456 v h) (neg2 b29) b173 b19 b61 b62 b444 b17 (neg2 b20) b70 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b25 : ¬ v 25 := u4x0 h.g5.c480 (neg2 b29) (neg2 b49) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g6.c536 (neg2 b33) (neg2 b49) (neg2 b53)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b341 : v 341 := u2x1 h.g28.c2457 (neg2 b482)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b36 : v 36 := u19x0 (d16457 v h) b465 (neg2 b341) b37 (neg2 b49) (neg2 b33) (neg2 b64) b526 b518 (neg2 b299) b63 b61 (neg2 b20) b583 (neg2 b376) (neg2 b380) (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b26 : ¬ v 26 := u4x0 h.g5.c456 (neg2 b27) (neg2 b42) (neg2 b43)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u7x7 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b207 b206

theorem d16459 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 37 ∨ ¬ v 27 ∨ ¬ v 341 ∨ ¬ v 33 ∨ ¬ v 509 ∨ v 526 ∨ v 518 ∨ ¬ v 49 ∨ ¬ v 64 ∨ v 63 ∨ v 61 ∨ ¬ v 20 ∨ v 583 ∨ ¬ v 376 ∨ ¬ v 380 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b465 : v 465 := u19x1 (d16457 v h) b36 (neg2 b341) b37 (neg2 b49) (neg2 b33) (neg2 b64) b526 b518 (neg2 b299) b63 b61 (neg2 b20) b583 (neg2 b376) (neg2 b380) (neg2 b378) (neg2 b60) (neg2 b18)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b38 : v 38 := u9x1 (d15712 v h) (neg2 b64) b614 b586 (neg2 b299) b37 b583 b242 b241
  have b287 : v 287 := u2x1 h.g27.c2372 (neg2 b465)
  have b54 : ¬ v 54 := u4x3 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b49)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  exact u5x5 (d9965 v h) (neg2 b64) (neg2 b380) b30 b497 b498

theorem d16460 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 42 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 522 ∨ v 63 ∨ ¬ v 6 ∨ ¬ v 137 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b8 : v 8 := u3x2 h.g12.c1038 (neg2 b207) (neg2 b85)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b43 : ¬ v 43 := u4x3 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42)
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  exact u2x2 h.g30.c2604 (neg2 b521) b43

theorem d16461 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 94 ∨ v 44 ∨ ¬ v 42 ∨ v 277 ∨ v 582 ∨ ¬ v 341 ∨ ¬ v 64 ∨ ¬ v 275 ∨ ¬ v 86 ∨ v 17 ∨ v 615 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b280 : v 280 := u7x2 (d10009 v h) b17 (neg2 b86) b277 b276 b279 (neg2 b275)
  have b26 : v 26 := u3x2 h.g35.c3100 (neg2 b580) (neg2 b60)
  have b30 : v 30 := u3x2 h.g35.c3104 (neg2 b580) (neg2 b64)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b46 : ¬ v 46 := u4x3 h.g5.c459 (neg2 b26) (neg2 b30) (neg2 b42)
  have b616 : v 616 := u5x4 (d10281 v h) b44 (neg2 b341) (neg2 b103) b615
  exact u3x3 h.g39.c3483 (neg2 b616) (neg2 b64) b46

theorem d16462 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 29 ∨ ¬ v 6 ∨ ¬ v 86 ∨ ¬ v 137 ∨ v 19 ∨ v 61 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u12x0 (d16453 v h) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b548 : v 548 := u7x1 (d16452 v h) (neg2 b275) (neg2 b86) b19 b444 b17 b443
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b37 : ¬ v 37 := u4x1 h.g6.c536 (neg2 b33) (neg2 b49) (neg2 b53)
  have b1 : ¬ v 1 := u4x0 h.g1.c144 (neg2 b9) (neg2 b49) (neg2 b53)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b36 : v 36 := u19x0 (d16459 v h) b37 (neg2 b27) (neg2 b341) (neg2 b33) (neg2 b509) b526 b518 (neg2 b49) (neg2 b64) b63 b61 (neg2 b20) b583 (neg2 b376) (neg2 b380) (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b207 : ¬ v 207 := u9x0 (d16460 v h) (neg2 b42) (neg2 b36) (neg2 b27) b522 b63 (neg2 b6) (neg2 b137) (neg2 b377)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b25 : v 25 := u13x0 (d16461 v h) (neg2 b94) b44 (neg2 b42) b277 b582 (neg2 b341) (neg2 b64) (neg2 b275) (neg2 b86) b17 b615 (neg2 b60)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d16463 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 27 ∨ ¬ v 293 ∨ ¬ v 64 ∨ ¬ v 41 ∨ v 414 ∨ v 299 ∨ ¬ v 375 ∨ v 393 ∨ v 389 ∨ v 385 ∨ v 63 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 376 ∨ v 411 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b8 : ¬ v 8 := u12x6 (d16235 v h) (neg2 b2) (neg2 b6) (neg2 b27) b389 (neg2 b26) (neg2 b20) b393 (neg2 b378) (neg2 b377) b59 (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  exact u3x3 h.g23.c2069 (neg2 b375) (neg2 b353) b11

theorem d16464 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 7 ∨ ¬ v 27 ∨ v 393 ∨ v 389 ∨ v 385 ∨ v 173 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u3x2 h.g12.c1038 (neg2 b207) (neg2 b85)
  have b51 : ¬ v 51 := u14x1 (d16454 v h) (neg2 b207) (neg2 b27) b393 b385 b389 b173 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16465 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 207 ∨ v 29 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d16466 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 19 ∨ v 61 ∨ v 62 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b63 : ¬ v 63 := u12x0 (d16453 v h) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : ¬ v 29 := u11x0 (d16458 v h) b173 b19 b61 b62 b444 b17 (neg2 b20) b70 b69 b476
  have b275 : ¬ v 275 := u13x0 (d16462 v h) b29 (neg2 b6) (neg2 b86) (neg2 b137) b19 b61 b444 b17 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b36 : v 36 := u23x0 (d16463 v h) (neg2 b27) (neg2 b293) (neg2 b64) (neg2 b41) b414 b299 (neg2 b375) b393 b389 b385 b63 (neg2 b6) (neg2 b85) (neg2 b20) b507 (neg2 b376) b411 (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b281 : ¬ v 281 := u9x5 (d15692 v h) b34 b614 b586 b612 b584 b583 b242 b241
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b12 : v 12 := u5x2 (d9917 v h) (neg2 b64) (neg2 b380) b434 b433
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b207 : ¬ v 207 := u14x0 (d16464 v h) (neg2 b7) (neg2 b27) b393 b389 b385 b173 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b28 : v 28 := u9x7 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b29
  have b31 : v 31 := u7x2 (d5674 v h) b507 b580 b63 b476 (neg2 b94) b29
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b39 : ¬ v 39 := u4x3 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36)
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d16467 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 9 ∨ ¬ v 509 ∨ ¬ v 49 ∨ v 390 ∨ v 386 ∨ v 445 ∨ ¬ v 275 ∨ v 207 ∨ v 444 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b25 : ¬ v 25 := u4x0 h.g5.c480 (neg2 b29) (neg2 b49) (neg2 b53)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b26 : v 26 := u3x2 h.g35.c3100 (neg2 b580) (neg2 b60)
  have b42 : ¬ v 42 := u4x2 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b43)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  exact u5x5 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386 b2

theorem d16468 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 26 ∨ ¬ v 580 ∨ ¬ v 576 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  have b32 : v 32 := u3x2 h.g35.c3105 (neg2 b580) (neg2 b66)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d16469 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 207 ∨ ¬ v 93 ∨ v 19 ∨ v 61 ∨ v 444 ∨ v 21 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b576 : v 576 := u6x1 (d12004 v h) (neg2 b275) b444 b17 b19 (neg2 b93)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b37 : ¬ v 37 := u4x1 h.g6.c536 (neg2 b33) (neg2 b49) (neg2 b53)
  have b29 : ¬ v 29 := u15x0 (d16467 v h) (neg2 b53) (neg2 b9) (neg2 b509) (neg2 b49) b390 b386 b445 (neg2 b275) b207 b444 (neg2 b58) b59 (neg2 b60) b476
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b580 : v 580 := u6x5 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94)
  have b26 : v 26 := u3x2 h.g35.c3100 (neg2 b580) (neg2 b60)
  have b66 : ¬ v 66 := u5x0 (d16468 v h) (neg2 b26) (neg2 b580) (neg2 b576) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d16470 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 614 ∨ v 537 ∨ v 517 ∨ v 63 ∨ ¬ v 445 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b56 : ¬ v 56 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b50)
  have b538 : v 538 := u5x3 (d9996 v h) b63 (neg2 b382) b40 b537
  exact u2x2 h.g30.c2651 (neg2 b538) b56

theorem d16471 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 61 ∨ v 62 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b173 : v 173 := u10x0 (d16466 v h) b19 b61 b62 b444 b17 (neg2 b20) b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b275 : ¬ v 275 := u11x0 (d16469 v h) b207 (neg2 b93) b19 b61 b444 b21 b17 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x1 (d12003 v h) (neg2 b323) b444 b17 b575 b19 (neg2 b93)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b36 : ¬ v 36 := u11x0 (d16470 v h) b614 b537 b517 b63 (neg2 b445) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u5x2 (d16468 v h) (neg2 b66) (neg2 b26) (neg2 b576) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u9x9 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28 b29

theorem d16473 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 173 ∨ v 445 ∨ ¬ v 275 ∨ ¬ v 19 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b3 : v 3 := u5x0 (d10476 v h) (neg2 b275) b546 b544 (neg2 b85)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d16474 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 323 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d16475 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : ¬ v 7 := u9x0 (d16474 v h) b323 (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16479 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 389 ∨ v 385 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inl z))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16480 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : ¬ v 7 := u10x0 (d16479 v h) b389 b385 (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16481 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 61 ∨ v 19 ∨ v 444 ∨ v 17 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b86 : ¬ v 86 := u7x2 (d16452 v h) (neg2 b275) b548 b19 b444 b17 b443
  have b93 : ¬ v 93 := u6x5 (d12004 v h) (neg2 b275) b576 b444 b17 b19
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d16482 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 19 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 373 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 75 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b275 : ¬ v 275 := u6x0 (d16481 v h) (neg2 b61) b19 b444 b17 (neg2 b68)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u8x2 (d16234 v h) b17 b19 b576 b548 (neg2 b323) (neg2 b75) (neg2 b58)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d16483 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 62 ∨ ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g32.c2803 (neg2 b552) (neg2 b60)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  exact u4x4 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26) (neg2 b28)

theorem d16484 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 9 ∨ ¬ v 509 ∨ v 554 ∨ ¬ v 49 ∨ v 390 ∨ v 386 ∨ v 445 ∨ ¬ v 275 ∨ v 552 ∨ v 444 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b207 : v 207 := u15x9 (d16467 v h) (neg2 b29) (neg2 b53) (neg2 b9) (neg2 b509) (neg2 b49) b390 b386 b445 (neg2 b275) b444 (neg2 b58) b59 (neg2 b60) b476
  have b25 : ¬ v 25 := u4x0 h.g5.c480 (neg2 b29) (neg2 b49) (neg2 b53)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  exact u5x5 (d10478 v h) b25 (neg2 b275) b554 b552 (neg2 b87)

end Cached8101.AsymSevenEight
