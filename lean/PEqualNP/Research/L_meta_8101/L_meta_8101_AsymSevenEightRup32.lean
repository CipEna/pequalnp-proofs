import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup31

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15399 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 477 ∨ ¬ v 6 ∨ v 508 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 61 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b39 : ¬ v 39 := u4x1 h.g6.c556 (neg2 b37) (neg2 b53) (neg2 b55)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d15400 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 3 ∨ ¬ v 281 ∨ v 477 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 376 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b29 : ¬ v 29 := u4x1 h.g5.c430 (neg2 b26) (neg2 b34) (neg2 b37)
  exact u9x9 (d15242 v h) (neg2 b509) b207 (neg2 b26) b580 b29 (neg2 b2) (neg2 b68) b33 b476

theorem d15401 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 548 ∨ ¬ v 374 ∨ v 614 ∨ ¬ v 347 ∨ ¬ v 281 ∨ ¬ v 444 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b93 : ¬ v 93 := u9x0 (d15381 v h) b578 b21 b614 (neg2 b281) (neg2 b275) (neg2 b444) b33 b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10515 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b374)

theorem d15402 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 173 ∨ ¬ v 275 ∨ v 614 ∨ ¬ v 61 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15403 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ ¬ v 45 ∨ v 509 ∨ ¬ v 281 ∨ v 477 ∨ ¬ v 6 ∨ v 508 ∨ ¬ v 444 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : v 21 := u10x0 (d15401 v h) b548 (neg2 b374) b614 (neg2 b347) (neg2 b281) (neg2 b444) b33 b18 b69
  have b550 : ¬ v 550 := u14x0 (d15390 v h) (neg2 b21) b477 (neg2 b45) b394 b402 b509 b508 b475 (neg2 b378) (neg2 b380) b507 b59 b476
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b35 : v 35 := u6x0 (d15402 v h) (neg2 b173) (neg2 b275) b614 (neg2 b61) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b20 : ¬ v 20 := u4x0 h.g4.c383 (neg2 b21) (neg2 b44) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  exact u4x4 h.g4.c388 (neg2 b21) (neg2 b23) (neg2 b45) (neg2 b47)

theorem d15404 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 22 ∨ ¬ v 19 ∨ ¬ v 64 ∨ ¬ v 45 ∨ ¬ v 275 ∨ ¬ v 36 ∨ v 614 ∨ ¬ v 347 ∨ v 426 ∨ ¬ v 6 ∨ ¬ v 378 ∨ v 242 ∨ v 241 ∨ v 60 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b584 : ¬ v 584 := u3x0 h.g36.c3145 (neg2 b64) b38
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  exact u5x5 (d10484 v h) (neg2 b275) b33 b586 (neg2 b95) b584

theorem d15405 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 477 ∨ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b508 : ¬ v 508 := u7x0 (d15364 v h) b4 b10 b33 b18 b69 b476
  have b6 : v 6 := u10x0 (d15398 v h) b508 (neg2 b58) (neg2 b444) b4 b10 b33 b59 b18 b476
  have b281 : v 281 := u11x0 (d15399 v h) b477 (neg2 b6) b508 (neg2 b58) b60 (neg2 b61) b10 b33 b59 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b414 : ¬ v 414 := u14x0 (d15400 v h) (neg2 b3) (neg2 b281) b477 (neg2 b6) (neg2 b2) b508 (neg2 b376) (neg2 b68) (neg2 b61) b10 b33 b59 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b548 : v 548 := u12x0 (d15403 v h) (neg2 b45) b509 (neg2 b281) b477 (neg2 b6) b508 (neg2 b444) b33 b18 b69 b476
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b35 : ¬ v 35 := u16x0 (d15404 v h) (neg2 b22) (neg2 b19) (neg2 b64) (neg2 b45) (neg2 b275) (neg2 b36) b614 (neg2 b347) b426 (neg2 b6) (neg2 b378) b242 b241 b60 b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b586 : v 586 := u5x2 (d10484 v h) (neg2 b275) b33 (neg2 b95) b584
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b38 : v 38 := u5x2 (d9989 v h) (neg2 b64) (neg2 b380) b529 b530
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d15406 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 3 ∨ v 508 ∨ v 60 ∨ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d15407 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 508 ∨ ¬ v 58 ∨ v 60 ∨ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u6x0 (d15406 v h) b3 b508 b60 b10 b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d15408 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 548 ∨ v 550 ∨ v 578 ∨ v 614 ∨ ¬ v 509 ∨ ¬ v 375 ∨ ¬ v 477 ∨ v 547 ∨ v 575 ∨ ¬ v 444 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : ¬ v 93 := u8x0 (d15369 v h) b21 (neg2 b477) b578 b614 (neg2 b509) b575 (neg2 b444)
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10516 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b375)

theorem d15409 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 21 ∨ v 548 ∨ v 550 ∨ v 578 ∨ ¬ v 36 ∨ ¬ v 293 ∨ ¬ v 378 ∨ v 547 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : ¬ v 20 := u4x0 h.g4.c355 (neg2 b21) (neg2 b36) (neg2 b37)
  exact u10x10 (d15376 v h) b548 b20 (neg2 b37) (neg2 b21) (neg2 b293) b550 b578 (neg2 b378) b547 (neg2 b444)

theorem d15410 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ ¬ v 414 ∨ ¬ v 509 ∨ ¬ v 375 ∨ ¬ v 477 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 547 ∨ v 575 ∨ v 60 ∨ ¬ v 444 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b21 : v 21 := u13x0 (d15408 v h) b548 b550 b578 b614 (neg2 b509) (neg2 b375) (neg2 b477) b547 b575 (neg2 b444) b70 b69
  have b37 : ¬ v 37 := u10x0 (d15409 v h) (neg2 b21) b548 b550 b578 (neg2 b36) (neg2 b293) (neg2 b378) b547 (neg2 b444)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b20 : ¬ v 20 := u4x0 h.g4.c411 (neg2 b21) (neg2 b52) (neg2 b53)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b576 : v 576 := u8x3 (d11670 v h) (neg2 b293) b550 b578 b548 (neg2 b75) (neg2 b378) b20
  have b27 : v 27 := u5x3 (d9957 v h) (neg2 b61) (neg2 b377) b490 b489
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  exact u4x4 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d15411 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 19 ∨ ¬ v 64 ∨ v 522 ∨ ¬ v 53 ∨ ¬ v 414 ∨ v 389 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 375 ∨ ¬ v 293 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b54)
  have b30 : ¬ v 30 := u4x1 h.g6.c499 (neg2 b29) (neg2 b53) (neg2 b54)
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b53) (neg2 b54)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b580 : ¬ v 580 := u3x0 h.g35.c3104 (neg2 b64) b30
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b27 : v 27 := u5x3 (d9957 v h) (neg2 b61) (neg2 b377) b490 b489
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d15412 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 477 ∨ ¬ v 6 ∨ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u6x0 (d15407 v h) b508 (neg2 b58) b60 b10 b33
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b548 : v 548 := u17x0 (d15410 v h) b550 b578 (neg2 b53) (neg2 b414) (neg2 b509) (neg2 b375) (neg2 b477) (neg2 b3) (neg2 b6) b547 b575 b60 (neg2 b444) b33 b70 b69
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b588 : ¬ v 588 := u5x0 (d11338 v h) (neg2 b19) (neg2 b22) (neg2 b61) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b616 : ¬ v 616 := u5x0 (d15382 v h) (neg2 b22) (neg2 b19) (neg2 b64) (neg2 b61)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b54 : ¬ v 54 := u17x0 (d15411 v h) (neg2 b19) (neg2 b64) b522 (neg2 b53) (neg2 b414) b389 (neg2 b29) (neg2 b36) (neg2 b375) (neg2 b293) (neg2 b3) (neg2 b6) (neg2 b68) (neg2 b444) b33 b59
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b46)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b96 : ¬ v 96 := u5x2 (d10224 v h) b42 (neg2 b329) b587 b588
  have b103 : ¬ v 103 := u5x2 (d10285 v h) b42 (neg2 b329) b615 b616
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b89 : ¬ v 89 := u4x1 (d10167 v h) b353 b559 b560
  have b295 : ¬ v 295 := u3x0 h.g16.c1441 (neg2 b58) b7
  exact u6x6 (d10028 v h) b89 b298 b295 (neg2 b293) b297 b294

theorem d15413 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 43 ∨ ¬ v 63 ∨ ¬ v 45 ∨ ¬ v 347 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g6.c575 (neg2 b43) (neg2 b45) (neg2 b51)
  exact u6x6 (d11674 v h) b53 (neg2 b63) b49 (neg2 b275) (neg2 b347) b348

theorem d15414 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : v 444 := u7x0 (d15324 v h) b4 b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b508 : ¬ v 508 := u7x0 (d15364 v h) b4 b10 b33 b18 b69 b476
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b6 : v 6 := u10x0 (d15398 v h) b508 (neg2 b58) (neg2 b444) b4 b10 b33 b59 b18 b476
  have b3 : v 3 := u6x0 (d15407 v h) b508 (neg2 b58) b60 b10 b33
  have b477 : v 477 := u8x1 (d15405 v h) (neg2 b3) b4 b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b375 : ¬ v 375 := u9x0 (d15412 v h) (neg2 b477) (neg2 b6) b508 (neg2 b444) b10 b33 b18 b69
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b602 : ¬ v 602 := u3x0 h.g37.c3334 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b299 : ¬ v 299 := u2x1 h.g25.c2236 (neg2 b429)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b63 : v 63 := u13x0 (d15393 v h) (neg2 b8) (neg2 b7) (neg2 b26) (neg2 b25) b525 b517 (neg2 b3) b513 (neg2 b2) (neg2 b378) (neg2 b376) b33
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b600 : ¬ v 600 := u3x0 h.g37.c3318 (neg2 b63) b10
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b355 : ¬ v 355 := u5x0 (d15353 v h) (neg2 b78) (neg2 b7) (neg2 b8) (neg2 b58)
  have b51 : ¬ v 51 := u9x0 (d15413 v h) (neg2 b43) (neg2 b63) (neg2 b45) (neg2 b347) (neg2 b275) (neg2 b3) (neg2 b6) b348
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b353 : ¬ v 353 := u11x2 (d15354 v h) b51 b355 b311 (neg2 b7) (neg2 b2) (neg2 b281) (neg2 b293) b591 b619 (neg2 b61)
  have b35 : v 35 := u5x2 (d9981 v h) (neg2 b61) (neg2 b377) b522 b521
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d15415 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 6 ∨ ¬ v 375 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b27 : v 27 := u8x2 (d14688 v h) b26 b411 b18 b476 b444 b475 b60
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b29 : ¬ v 29 := u8x1 (d15215 v h) (neg2 b27) b60 (neg2 b58) b6 b444 b10 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15416 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 375 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b26 : v 26 := u12x0 (d15415 v h) b6 (neg2 b375) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b10 b18 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b25) (neg2 b26)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : ¬ v 43 := u4x3 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15417 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ v 60 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  exact u8x8 (d14688 v h) b26 b411 b27 b18 b476 b444 b475 b60

theorem d15418 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b6 : v 6 := u12x0 (d15416 v h) (neg2 b375) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b18 b476
  have b3 : ¬ v 3 := u9x0 (d15417 v h) (neg2 b6) (neg2 b25) b60 (neg2 b58) b444 (neg2 b4) b18 b476
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d15419 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 3 ∨ v 61 ∨ ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b42)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  exact u2x2 h.g27.c2352 (neg2 b457) b44

theorem d15420 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 6 ∨ v 61 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b375 : ¬ v 375 := u11x0 (d15418 v h) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b414 : ¬ v 414 := u9x0 (d15419 v h) (neg2 b3) b61 (neg2 b275) (neg2 b341) (neg2 b58) b444 (neg2 b4) b18
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b49 : ¬ v 49 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b50)
  have b29 : ¬ v 29 := u8x1 (d15215 v h) (neg2 b27) b60 (neg2 b58) b6 b444 b10 b18
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b79 : v 79 := u16x7 (d15263 v h) b477 (neg2 b45) (neg2 b43) b445 (neg2 b374) b29 (neg2 b2) b60 (neg2 b508) b206 (neg2 b58) b444 b59 b18 b476
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : ¬ v 44 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d15421 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 60 ∨ v 544 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b546 : v 546 := u10x2 (d15286 v h) (neg2 b137) (neg2 b275) (neg2 b8) (neg2 b414) (neg2 b445) b544 (neg2 b508) (neg2 b75) b476
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d15422 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b375 : ¬ v 375 := u11x0 (d15418 v h) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u12x0 (d15421 v h) (neg2 b275) b60 b544 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b18 b476
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u9x0 (d15419 v h) (neg2 b3) b61 (neg2 b275) (neg2 b341) (neg2 b58) b444 (neg2 b4) b18
  have b6 : v 6 := u14x1 (d15420 v h) (neg2 b3) b61 b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b59 b18 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b29 : ¬ v 29 := u13x1 (d15283 v h) b477 b5 b60 (neg2 b508) (neg2 b68) (neg2 b6) b444 b10 b33 b59 b18 b476
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10157 v h) (neg2 b281) b26 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15423 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 374 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b2 : ¬ v 2 := u8x4 (d15271 v h) (neg2 b414) b477 (neg2 b5) (neg2 b3) b475 b10 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x1 (d10389 v h) b2 b136 b138
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d15424 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 3 ∨ ¬ v 374 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b414 : ¬ v 414 := u11x0 (d15423 v h) b6 (neg2 b3) (neg2 b374) (neg2 b508) b477 (neg2 b58) b444 b10 b18 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b29 : ¬ v 29 := u8x1 (d15215 v h) (neg2 b27) b60 (neg2 b58) b6 b444 b10 b18
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b79 : v 79 := u16x7 (d15263 v h) b477 (neg2 b45) (neg2 b43) b445 (neg2 b374) b29 (neg2 b2) b60 (neg2 b508) b206 (neg2 b58) b444 b59 b18 b476
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d15425 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 58 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d15426 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b375 : ¬ v 375 := u11x0 (d15418 v h) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u12x0 (d15421 v h) (neg2 b275) b60 b544 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b18 b476
  have b61 : v 61 := u13x0 (d15422 v h) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b6 : v 6 := u13x0 (d15424 v h) (neg2 b3) (neg2 b374) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b10 b59 b18 b476
  have b329 : ¬ v 329 := u8x0 (d15425 v h) (neg2 b6) (neg2 b61) (neg2 b3) (neg2 b275) (neg2 b58) b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b29 : ¬ v 29 := u13x1 (d15283 v h) b477 b5 b60 (neg2 b508) (neg2 b68) (neg2 b6) b444 b10 b33 b59 b18 b476
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10157 v h) (neg2 b281) b26 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15428 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 27 ∨ ¬ v 93 ∨ v 576 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b19 : v 19 := u8x6 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d15429 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b60 : v 60 := u12x0 (d15426 v h) (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b19 : v 19 := u8x1 (d11247 v h) (neg2 b329) b443 b575 (neg2 b93) b576 b444 b18
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d15430 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 341 ∨ ¬ v 378 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d15431 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b414 : ¬ v 414 := u9x0 (d15430 v h) (neg2 b2) b508 (neg2 b341) (neg2 b378) (neg2 b4) b10 b33 b59
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b6 : v 6 := u8x4 (d15215 v h) (neg2 b27) (neg2 b29) b60 (neg2 b58) b444 b10 b18
  exact u12x12 (d15307 v h) (neg2 b341) b509 (neg2 b45) b426 b445 b60 b508 b443 (neg2 b378) (neg2 b6) b444 b507

theorem d15432 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 341 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b2 : ¬ v 2 := u9x1 (d15430 v h) (neg2 b414) b508 (neg2 b341) (neg2 b378) (neg2 b4) b10 b33 b59
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  exact u2x2 h.g23.c2076 (neg2 b385) b275

theorem d15433 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 3 ∨ v 92 ∨ v 78 ∨ v 63 ∨ v 207 ∨ v 206 ∨ v 242 ∨ v 241 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 508 ∨ v 477 ∨ v 475 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b42 : ¬ v 42 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  exact u4x4 h.g5.c453 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d15434 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 6 ∨ v 413 ∨ v 414 ∨ ¬ v 60 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u18x0 (d15433 v h) (neg2 b3) b92 b78 b63 b207 b206 b242 b241 (neg2 b74) (neg2 b76) b508 b477 b475 (neg2 b4) b10 b33 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b50 : ¬ v 50 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  have b12 : v 12 := u7x1 (d11822 v h) b546 b10 b414 (neg2 b287) b6 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b42)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b30 : v 30 := u5x2 (d9965 v h) (neg2 b64) (neg2 b380) b497 b498
  have b22 : v 22 := u5x2 (d9940 v h) b61 (neg2 b380) b466 b465
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  exact u3x3 h.g13.c1184 (neg2 b243) (neg2 b93) b21

theorem d15435 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 6 ∨ v 413 ∨ ¬ v 60 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u9x0 (d15432 v h) (neg2 b60) b508 (neg2 b341) (neg2 b58) (neg2 b4) b10 b33 b59
  have b3 : ¬ v 3 := u13x0 (d15434 v h) b6 b413 b414 (neg2 b60) b508 b477 (neg2 b58) (neg2 b4) b10 b33 b18 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b2 : v 2 := u6x4 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b142
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  have b36 : ¬ v 36 := u12x0 (d14035 v h) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148
  have b50 : ¬ v 50 := u4x2 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b54)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  exact u2x2 h.g26.c2341 (neg2 b453) b42

theorem d15436 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 374 ∨ ¬ v 60 ∨ ¬ v 58 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b19 : v 19 := u8x1 (d11247 v h) (neg2 b329) b443 b575 (neg2 b93) b576 b444 b18
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d15437 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 530 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 46 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 375 ∨ v 63 ∨ v 394 ∨ ¬ v 58 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b38 : ¬ v 38 := u4x1 h.g6.c524 (neg2 b36) (neg2 b44) (neg2 b46)
  exact u5x5 (d9988 v h) b63 (neg2 b380) b38 b529 b530

theorem d15438 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 12 ∨ v 375 ∨ v 6 ∨ v 78 ∨ v 63 ∨ ¬ v 68 ∨ ¬ v 60 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b42 : ¬ v 42 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b46)
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b335 : v 335 := u2x1 h.g26.c2342 (neg2 b454)
  have b54 : ¬ v 54 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b50)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b5 : ¬ v 5 := u12x0 (d15437 v h) b530 (neg2 b35) (neg2 b27) (neg2 b46) (neg2 b29) (neg2 b36) b375 b63 b394 (neg2 b58) b59
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b26 : ¬ v 26 := u10x0 (d15222 v h) (neg2 b27) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33 b59
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  exact u7x7 (d10081 v h) b6 (neg2 b85) b340 b337 (neg2 b335) b339 b336

theorem d15439 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 11 ∨ v 497 ∨ ¬ v 64 ∨ ¬ v 29 ∨ v 398 ∨ ¬ v 49 ∨ ¬ v 275 ∨ v 3 ∨ v 153 ∨ v 78 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 276 ∨ ¬ v 74 ∨ ¬ v 58 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b498 : v 498 := u5x4 (d9965 v h) (neg2 b64) (neg2 b380) b30 b497
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b54 : v 54 := u2x1 h.g28.c2503 (neg2 b498)
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b1 : ¬ v 1 := u4x0 h.g1.c145 (neg2 b11) (neg2 b49) (neg2 b54)
  have b154 : v 154 := u6x2 (d9817 v h) b78 (neg2 b74) b153 b152 b26
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u3x0 h.g15.c1328 (neg2 b99) b3
  exact u7x7 (d10011 v h) b3 (neg2 b85) b280 b277 b276 b279 (neg2 b275)

theorem d15440 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 11 ∨ v 497 ∨ ¬ v 64 ∨ ¬ v 29 ∨ ¬ v 49 ∨ ¬ v 374 ∨ v 3 ∨ v 6 ∨ v 78 ∨ ¬ v 68 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 58 ∨ v 444 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b5 : ¬ v 5 := u19x0 (d15439 v h) (neg2 b27) (neg2 b42) (neg2 b11) b497 (neg2 b64) (neg2 b29) b398 (neg2 b49) (neg2 b275) b3 b153 b78 (neg2 b173) (neg2 b85) b276 (neg2 b74) (neg2 b58) b59
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b26 : ¬ v 26 := u10x0 (d15222 v h) (neg2 b27) (neg2 b29) (neg2 b60) b5 b508 (neg2 b68) b444 b33 b59
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  exact u7x7 (d10081 v h) b6 (neg2 b85) b340 b337 (neg2 b335) b339 b336

theorem d15441 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 413 ∨ ¬ v 68 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b60 : v 60 := u11x0 (d15431 v h) b508 b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b414 : ¬ v 414 := u9x0 (d15432 v h) (neg2 b60) b508 (neg2 b341) (neg2 b58) (neg2 b4) b10 b33 b59
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b3 : ¬ v 3 := u13x0 (d15434 v h) b6 b413 b414 (neg2 b60) b508 b477 (neg2 b58) (neg2 b4) b10 b33 b18 b476
  have b375 : ¬ v 375 := u13x0 (d15435 v h) b6 b413 (neg2 b60) b508 b477 (neg2 b58) (neg2 b4) b10 b33 b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b46 : ¬ v 46 := u17x0 (d15438 v h) (neg2 b12) b375 b6 b78 b63 (neg2 b68) (neg2 b60) b508 b477 (neg2 b58) b444 (neg2 b4) b33 b59 b18 b476
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b529 : ¬ v 529 := u2x0 h.g30.c2626 b46
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b2 : ¬ v 2 := u4x0 h.g0.c11 (neg2 b11) (neg2 b4) (neg2 b12)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b27 : ¬ v 27 := u19x0 (d15440 v h) (neg2 b42) (neg2 b11) b497 (neg2 b64) (neg2 b29) (neg2 b49) (neg2 b374) b3 b6 b78 (neg2 b68) (neg2 b60) b508 (neg2 b58) b444 b33 b59 b18
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b22 : v 22 := u5x2 (d9940 v h) b61 (neg2 b380) b466 b465
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b54 : ¬ v 54 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b38 : v 38 := u5x2 (d9988 v h) b63 (neg2 b380) b529 b530
  have b20 : v 20 := u8x1 (d5982 v h) (neg2 b341) (neg2 b93) b576 b444 b443 b575 b19
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d15442 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 6 ∨ v 413 ∨ v 414 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 206 ∨ v 242 ∨ v 241 ∨ ¬ v 74 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b544 : v 544 := u13x4 (d15312 v h) (neg2 b323) b477 (neg2 b173) (neg2 b85) b508 b206 b543 b475 (neg2 b6) b10 b33 b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d15443 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 374 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 60 ∨ ¬ v 341 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b50 : ¬ v 50 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b104 : ¬ v 104 := u5x2 (d10294 v h) b51 (neg2 b287) b620 b619
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b343 : v 343 := u6x2 (d10084 v h) b90 b342 (neg2 b341) b345 b346
  exact u3x3 h.g20.c1813 (neg2 b343) (neg2 b58) b7

theorem d15444 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 12 ∨ v 390 ∨ v 402 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b43) (neg2 b46)

theorem d15445 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ ¬ v 68 ∨ v 508 ∨ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b60 : v 60 := u11x0 (d15431 v h) b508 b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b414 : ¬ v 414 := u9x0 (d15432 v h) (neg2 b60) b508 (neg2 b341) (neg2 b58) (neg2 b4) b10 b33 b59
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b6 : v 6 := u13x0 (d15441 v h) b413 (neg2 b68) b508 b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b323 : ¬ v 323 := u17x0 (d15442 v h) (neg2 b6) b413 b414 (neg2 b173) (neg2 b85) b206 b242 b241 (neg2 b74) b508 b477 (neg2 b58) (neg2 b4) b10 b33 b476
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b3 : ¬ v 3 := u11x0 (d15443 v h) (neg2 b49) (neg2 b36) (neg2 b374) (neg2 b6) b63 (neg2 b60) (neg2 b341) (neg2 b58) (neg2 b4) b18
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b2 : ¬ v 2 := u8x0 (d15444 v h) (neg2 b12) b390 b402 (neg2 b6) (neg2 b58) (neg2 b4) b59
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : ¬ v 43 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b42)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d15446 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b508 : ¬ v 508 := u9x0 (d15429 v h) b477 (neg2 b58) b444 b10 b33 b18 b69 b476
  have b60 : v 60 := u11x0 (d15431 v h) b508 b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b413 : v 413 := u12x0 (d15445 v h) (neg2 b68) b508 b477 (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b27 : ¬ v 27 := u9x1 (d15428 v h) (neg2 b281) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u5x5 (d10366 v h) (neg2 b335) b27 b477 b476 b475

theorem d15447 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 417 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ v 386 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 477 ∨ v 547 ∨ ¬ v 376 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 4 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b52 : ¬ v 52 := u11x0 (d15253 v h) (neg2 b20) (neg2 b53) (neg2 b51) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15448 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b51 : ¬ v 51 := u16x0 (d15447 v h) (neg2 b53) b417 (neg2 b445) b550 b578 b386 b60 (neg2 b63) (neg2 b477) b547 (neg2 b376) (neg2 b378) b575 (neg2 b4) b59
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b29 : ¬ v 29 := u12x2 (d15299 v h) (neg2 b445) (neg2 b477) (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b58) (neg2 b6) b10 b18 b69
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b375 : ¬ v 375 := u19x0 (d15298 v h) b550 b578 (neg2 b53) (neg2 b329) b413 (neg2 b445) (neg2 b477) (neg2 b5) b60 (neg2 b63) (neg2 b75) b547 (neg2 b379) (neg2 b378) b575 (neg2 b6) b70 b69
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x1 (d10389 v h) b2 b136 b138
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b207 : ¬ v 207 := u4x1 h.g41.c3764 (neg2 b137) (neg2 b414) (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u6x6 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94) b580

theorem d15449 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 445 ∨ ¬ v 508 ∨ ¬ v 477 ∨ v 443 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  exact u6x6 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)

theorem d15451 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  exact u3x3 h.g23.c2059 (neg2 b374) (neg2 b293) b7

theorem d15452 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b413 : ¬ v 413 := u9x0 (d15451 v h) (neg2 b68) (neg2 b508) (neg2 b477) (neg2 b58) b444 (neg2 b4) b18 b476
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b60 : v 60 := u11x1 (d15448 v h) b413 (neg2 b508) (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b18 b69 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b172 : ¬ v 172 := u4x1 h.g41.c3724 (neg2 b137) (neg2 b414) (neg2 b445)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u7x7 (d13191 v h) b578 (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576

theorem d15453 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 2 ∨ v 60 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 507 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b6 : v 6 := u8x4 (d15215 v h) (neg2 b27) (neg2 b29) b60 (neg2 b58) b444 b10 b18
  have b5 : v 5 := u9x3 (d15284 v h) (neg2 b445) (neg2 b477) (neg2 b29) b60 (neg2 b58) b10 b59 b18
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d15454 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b414 : ¬ v 414 := u12x0 (d15453 v h) (neg2 b2) b60 b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b507 b59 b18
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d15455 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 477 ∨ v 443 ∨ v 575 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : ¬ v 27 := u7x3 (d13191 v h) b578 (neg2 b445) (neg2 b477) b575 (neg2 b93) b576
  exact u3x3 h.g28.c2437 (neg2 b477) (neg2 b287) b27

theorem d15456 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 2 ∨ ¬ v 359 ∨ ¬ v 445 ∨ v 92 ∨ v 78 ∨ v 148 ∨ v 252 ∨ v 81 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  exact u2x2 h.g14.c1220 (neg2 b254) (neg2 b99)

theorem d15457 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 445 ∨ v 92 ∨ v 413 ∨ v 81 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b375 : ¬ v 375 := u19x0 (d15456 v h) (neg2 b2) (neg2 b359) (neg2 b445) b92 b78 b148 b252 b81 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b72) b508 (neg2 b477) (neg2 b4) b10 b33 b18
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b21 : v 21 := u10x6 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b444 b19 (neg2 b75)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15458 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 445 ∨ v 92 ∨ v 6 ∨ v 78 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 300 ∨ v 288 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 10 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b304 : ¬ v 304 := u3x0 h.g17.c1508 (neg2 b99) b10
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b289 : v 289 := u7x4 (d10025 v h) b6 (neg2 b85) b292 b291 b288 (neg2 b287)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b5 : v 5 := u3x2 h.g16.c1396 (neg2 b289) (neg2 b58)
  have b301 : v 301 := u7x3 (d10037 v h) b10 (neg2 b85) (neg2 b299) b300 b303 b304
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u3x3 h.g17.c1486 (neg2 b301) (neg2 b58) b9

theorem d15459 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 6 ∨ v 413 ∨ v 81 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b60 : v 60 := u10x0 (d15454 v h) b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b2 : ¬ v 2 := u15x0 (d15457 v h) (neg2 b445) b92 b413 b81 (neg2 b60) b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b18 b476
  have b509 : ¬ v 509 := u16x0 (d15458 v h) (neg2 b445) b92 b6 b78 (neg2 b93) (neg2 b85) b300 b288 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b477) (neg2 b58) b10 b18
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b12 : v 12 := u7x1 (d11822 v h) b546 b10 b414 (neg2 b287) b6 (neg2 b85)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b42)
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b465 : ¬ v 465 := u2x0 h.g27.c2374 b46
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b22 : v 22 := u5x2 (d9940 v h) b61 (neg2 b380) b466 b465
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d15460 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 413 ∨ v 81 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b60 : v 60 := u10x0 (d15454 v h) b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b445 : ¬ v 445 := u14x0 (d15459 v h) b6 b413 b81 b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b5 : v 5 := u13x0 (d15318 v h) (neg2 b29) (neg2 b36) (neg2 b335) (neg2 b477) (neg2 b93) b576 b508 (neg2 b58) b444 b33 b59 b476
  have b374 : ¬ v 374 := u7x0 (d15320 v h) (neg2 b5) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b38 : ¬ v 38 := u6x2 (d10931 v h) b414 b411 (neg2 b544) (neg2 b34) b413
  exact u3x3 h.g39.c3442 (neg2 b612) (neg2 b64) b38

theorem d15461 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 17 ∨ v 580 ∨ ¬ v 578 ∨ ¬ v 27 ∨ v 389 ∨ v 63 ∨ ¬ v 173 ∨ v 206 ∨ v 242 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15462 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 6 ∨ v 63 ∨ ¬ v 173 ∨ v 576 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ ¬ v 4 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b509 : v 509 := u16x0 (d15461 v h) (neg2 b17) b580 (neg2 b578) (neg2 b27) b389 b63 (neg2 b173) b206 b242 b508 (neg2 b477) (neg2 b58) b33 b59 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15463 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 81 ∨ v 508 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b60 : v 60 := u10x0 (d15454 v h) b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b6 : v 6 := u13x0 (d15460 v h) b413 b81 b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b445 : ¬ v 445 := u13x0 (d15462 v h) (neg2 b6) b63 (neg2 b173) b576 (neg2 b60) b508 (neg2 b477) (neg2 b58) (neg2 b4) b33 b59 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b5 : v 5 := u13x0 (d15318 v h) (neg2 b29) (neg2 b36) (neg2 b335) (neg2 b477) (neg2 b93) b576 b508 (neg2 b58) b444 b33 b59 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b374 : ¬ v 374 := u7x0 (d15320 v h) (neg2 b5) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b50)
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  exact u2x2 h.g24.c2147 (neg2 b410) b56

theorem d15464 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b477 : v 477 := u8x0 (d15446 v h) (neg2 b58) b444 b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b508 : ¬ v 508 := u9x0 (d15452 v h) (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b18 b69 b476
  have b60 : v 60 := u10x0 (d15454 v h) b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b413 : v 413 := u12x0 (d15463 v h) b81 b508 (neg2 b477) (neg2 b58) b444 (neg2 b4) b10 b33 b59 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b19 : v 19 := u8x6 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b20 : v 20 := u11x9 (d12705 v h) (neg2 b293) (neg2 b19) b508 b576 b444 b507 b443 b575 b509 (neg2 b93)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d15465 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 376 ∨ v 63 ∨ v 61 ∨ v 75 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b3 : ¬ v 3 := u4x0 h.g3.c281 (neg2 b4) (neg2 b49) (neg2 b50)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u3x3 h.g24.c2183 (neg2 b413) (neg2 b275) b3

theorem d15466 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : ¬ v 58 := u7x0 (d15464 v h) b444 b10 b33 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b413 : ¬ v 413 := u9x0 (d15465 v h) (neg2 b376) b63 b61 b75 (neg2 b4) b10 b33 b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b341 : ¬ v 341 := u9x3 (d15430 v h) (neg2 b414) (neg2 b2) b508 (neg2 b378) (neg2 b4) b10 b33 b59
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : ¬ v 6 := u11x6 (d15323 v h) (neg2 b445) (neg2 b378) b63 b61 b60 b75 b10 b33 b18 b476
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d15467 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 477 ∨ ¬ v 508 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15466 v h) b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b6 : ¬ v 6 := u9x1 (d15345 v h) (neg2 b414) b477 (neg2 b508) (neg2 b444) b10 b18 b69 b476
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : ¬ v 281 := u7x1 (d15336 v h) (neg2 b329) b6 b576 b548 (neg2 b376) b18
  have b374 : ¬ v 374 := u15x1 (d15333 v h) b281 b550 b578 (neg2 b414) b6 b477 (neg2 b508) b60 (neg2 b444) b10 b33 b70 b69 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d15468 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 604 ∨ ¬ v 45 ∨ v 6 ∨ v 414 ∨ v 477 ∨ ¬ v 21 ∨ v 576 ∨ ¬ v 508 ∨ v 206 ∨ ¬ v 68 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 60 ∨ v 79 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b17 : v 17 := u3x2 h.g35.c3074 (neg2 b578) (neg2 b323)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : ¬ v 23 := u7x2 (d10821 v h) b476 b477 (neg2 b17) (neg2 b323) (neg2 b359) b475
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b606 : ¬ v 606 := u3x0 h.g38.c3377 (neg2 b359) b23
  have b5 : ¬ v 5 := u4x0 h.g0.c73 (neg2 b13) (neg2 b27) (neg2 b31)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b100 : ¬ v 100 := u6x2 (d10260 v h) (neg2 b281) b18 b604 b603 b606
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d15469 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 414 ∨ v 477 ∨ ¬ v 21 ∨ v 612 ∨ v 576 ∨ v 548 ∨ ¬ v 508 ∨ ¬ v 68 ∨ v 60 ∨ v 79 ∨ ¬ v 61 ∨ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b37 : ¬ v 37 := u4x1 h.g6.c519 (neg2 b35) (neg2 b43) (neg2 b45)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b375 : ¬ v 375 := u18x0 (d15468 v h) b604 (neg2 b45) b6 b414 b477 (neg2 b21) b576 (neg2 b508) b206 (neg2 b68) (neg2 b73) (neg2 b72) (neg2 b57) b60 b79 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b86 : ¬ v 86 := u23x0 (d15340 v h) (neg2 b3) (neg2 b275) b612 b584 (neg2 b45) (neg2 b281) b477 b548 (neg2 b21) (neg2 b35) (neg2 b508) (neg2 b58) b206 b242 b241 b276 (neg2 b74) b60 b33 b59 b18 b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d15470 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 508 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d15466 v h) b10 b33 b18 b69 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b414 : ¬ v 414 := u8x0 (d15467 v h) b477 (neg2 b508) b10 b33 b18 b69 b476
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b6 : v 6 := u17x0 (d15469 v h) b414 b477 (neg2 b21) b612 b576 b548 (neg2 b508) (neg2 b68) b60 b79 (neg2 b61) b10 b33 b59 b18 b476
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b275 : ¬ v 275 := u10x1 (d15361 v h) b477 (neg2 b6) (neg2 b508) (neg2 b444) b10 b33 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b102 : ¬ v 102 := u5x4 (d10278 v h) (neg2 b281) b34 b614 b612
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b208 : ¬ v 208 := u5x4 (d10494 v h) b476 b475 (neg2 b243) (neg2 b508)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u6x6 (d13048 v h) b208 (neg2 b508) b476 b207 (neg2 b173) b206

theorem d15471 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 293 ∨ ¬ v 508 ∨ ¬ v 444 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b6 : v 6 := u9x2 (d15351 v h) (neg2 b414) (neg2 b293) (neg2 b508) (neg2 b444) b10 b33 b18 b69
  have b375 : ¬ v 375 := u9x2 (d15359 v h) (neg2 b414) (neg2 b293) (neg2 b508) (neg2 b444) b10 b33 b18 b69
  have b374 : ¬ v 374 := u11x2 (d15363 v h) (neg2 b329) (neg2 b293) (neg2 b6) b576 b548 (neg2 b21) (neg2 b444) b10 b18 b69
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d15472 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 6 ∨ ¬ v 26 ∨ ¬ v 281 ∨ v 414 ∨ ¬ v 35 ∨ v 612 ∨ ¬ v 508 ∨ v 206 ∨ v 242 ∨ v 241 ∨ ¬ v 68 ∨ ¬ v 73 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d15473 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 8 ∨ ¬ v 281 ∨ ¬ v 293 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d15474 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15466 v h) b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b477 : v 477 := u7x0 (d15470 v h) (neg2 b508) b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b414 : ¬ v 414 := u8x0 (d15471 v h) (neg2 b293) (neg2 b508) (neg2 b444) b10 b33 b18 b69
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b374 : ¬ v 374 := u5x0 (d15473 v h) (neg2 b8) (neg2 b281) (neg2 b293) (neg2 b4)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b6 : v 6 := u16x1 (d15472 v h) (neg2 b375) (neg2 b26) (neg2 b281) b414 (neg2 b35) b612 (neg2 b508) b206 b242 b241 (neg2 b68) (neg2 b73) b33 b18 b476
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b102 : ¬ v 102 := u5x4 (d10278 v h) (neg2 b281) b34 b614 b612
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15475 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 6 ∨ ¬ v 45 ∨ ¬ v 374 ∨ v 529 ∨ v 414 ∨ v 477 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 4 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b283 : v 283 := u25x1 (d15392 v h) b477 (neg2 b78) b529 (neg2 b3) (neg2 b45) (neg2 b281) b414 (neg2 b374) b6 (neg2 b2) b508 b587 b579 b475 (neg2 b378) (neg2 b377) b615 (neg2 b380) (neg2 b381) (neg2 b444) b33 b59 b18 b476
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d15476 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 374 ∨ ¬ v 413 ∨ ¬ v 2 ∨ ¬ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d15477 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 45 ∨ ¬ v 374 ∨ v 546 ∨ v 529 ∨ v 414 ∨ v 477 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 4 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b305 : ¬ v 305 := u5x0 (d15476 v h) (neg2 b374) (neg2 b413) (neg2 b2) (neg2 b4)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b136 : ¬ v 136 := u17x0 (d15475 v h) b6 (neg2 b45) (neg2 b374) b529 b414 b477 (neg2 b3) (neg2 b2) b508 (neg2 b68) (neg2 b444) (neg2 b4) b33 b59 b18 b476
  have b85 : ¬ v 85 := u5x4 (d10135 v h) b305 b546 b544 b543
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d15478 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u6x0 (d15466 v h) b10 b33 b18 b69 b476
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b508 : ¬ v 508 := u6x0 (d15474 v h) b10 b33 b18 b69 b476
  have b3 : v 3 := u6x0 (d15407 v h) b508 (neg2 b58) b60 b10 b33
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u9x0 (d15430 v h) (neg2 b2) b508 (neg2 b341) (neg2 b378) (neg2 b4) b10 b33 b59
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b6 : v 6 := u17x0 (d15477 v h) (neg2 b45) (neg2 b374) b546 b529 b414 b477 (neg2 b3) (neg2 b2) b508 (neg2 b68) (neg2 b444) (neg2 b4) b33 b59 b18 b476
  have b548 : v 548 := u12x0 (d15403 v h) (neg2 b45) b509 (neg2 b281) b477 (neg2 b6) b508 (neg2 b444) b33 b18 b69 b476
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b35 : ¬ v 35 := u16x0 (d15404 v h) (neg2 b22) (neg2 b19) (neg2 b64) (neg2 b45) (neg2 b275) (neg2 b36) b614 (neg2 b347) b426 (neg2 b6) (neg2 b378) b242 b241 b60 b33
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b43) (neg2 b45)
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  exact u2x2 h.g29.c2585 (neg2 b514) b49

theorem d15479 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 477 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 4 ∨ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u6x0 (d15407 v h) b508 (neg2 b58) b60 b10 b33
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b6 : ¬ v 6 := u9x2 (d15412 v h) (neg2 b375) (neg2 b477) b508 (neg2 b444) b10 b33 b18 b69
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b8 : v 8 := u16x0 (d15373 v h) (neg2 b36) b425 (neg2 b53) b389 b614 b586 (neg2 b509) b6 (neg2 b2) (neg2 b378) (neg2 b377) b60 (neg2 b61) b583 b59
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b36)
  have b21 : v 21 := u18x0 (d15374 v h) (neg2 b8) (neg2 b477) b550 b578 b538 b530 (neg2 b3) b614 (neg2 b509) b514 b6 (neg2 b382) (neg2 b380) b547 b575 (neg2 b444) b33
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b37 : ¬ v 37 := u15x0 (d15377 v h) (neg2 b21) (neg2 b293) b550 b578 (neg2 b53) b393 (neg2 b509) b6 (neg2 b2) (neg2 b378) (neg2 b377) b547 (neg2 b444) b59
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d15480 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : v 4 := u6x0 (d15414 v h) b10 b33 b18 b69 b476
  have b444 : v 444 := u6x0 (d15466 v h) b10 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b508 : ¬ v 508 := u6x0 (d15474 v h) b10 b33 b18 b69 b476
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b477 : v 477 := u6x0 (d15478 v h) b10 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b414 : ¬ v 414 := u9x0 (d15479 v h) (neg2 b477) b508 (neg2 b444) (neg2 b4) b10 b33 b18 b69
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d15481 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 323 ∨ v 450 ∨ ¬ v 414 ∨ v 477 ∨ ¬ v 58 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b41 : ¬ v 41 := u7x2 (d15322 v h) b477 (neg2 b323) (neg2 b42) (neg2 b329) b475 b476
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b20 : v 20 := u5x2 (d9932 v h) b61 (neg2 b378) b457 b458
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15482 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 172 ∨ v 580 ∨ v 582 ∨ v 29 ∨ ¬ v 287 ∨ v 579 ∨ v 206 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b208 : v 208 := u6x0 (d10536 v h) b29 b27 (neg2 b172) b206 b242
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15483 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 79 ∨ ¬ v 136 ∨ ¬ v 19 ∨ v 29 ∨ v 9 ∨ ¬ v 3 ∨ ¬ v 375 ∨ ¬ v 51 ∨ v 6 ∨ v 437 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 414 ∨ v 477 ∨ v 444 ∨ v 60 ∨ v 603 ∨ v 579 ∨ v 551 ∨ v 547 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ v 575 ∨ ¬ v 380 ∨ ¬ v 381 ∨ ¬ v 508 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b17 : ¬ v 17 := u4x0 h.g3.c310 (neg2 b19) (neg2 b25) (neg2 b27)
  have b53 : ¬ v 53 := u31x1 (d15252 v h) b477 (neg2 b51) b437 b550 b578 b606 (neg2 b414) (neg2 b375) (neg2 b27) b29 b5 (neg2 b3) b79 (neg2 b136) b60 (neg2 b508) (neg2 b75) b603 b579 b551 b547 b443 b475 b575 (neg2 b380) (neg2 b381) b6 b444 b59 b476
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d15484 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 6 ∨ v 4 ∨ v 413 ∨ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b572 : ¬ v 572 := u3x0 h.g34.c3019 (neg2 b61) b6
  have b85 : ¬ v 85 := u6x3 (d11552 v h) b6 b546 b543 (neg2 b61) (neg2 b287)
  have b99 : ¬ v 99 := u9x2 (d14654 v h) (neg2 b329) b600 b4 b599 b443 b18 b444 b6
  have b92 : ¬ v 92 := u6x5 (d10196 v h) b6 (neg2 b287) b574 b572 b571
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b27 : ¬ v 27 := u32x0 (d15483 v h) b79 (neg2 b136) (neg2 b19) b29 b9 (neg2 b3) (neg2 b375) (neg2 b51) b6 b437 (neg2 b445) b550 b578 b606 (neg2 b414) b477 b444 b60 b603 b579 b551 b547 (neg2 b379) b443 b475 b575 (neg2 b380) (neg2 b381) (neg2 b508) b59 b476
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15485 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 287 ∨ v 550 ∨ v 578 ∨ ¬ v 8 ∨ v 413 ∨ v 477 ∨ v 60 ∨ v 579 ∨ v 547 ∨ v 475 ∨ v 575 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d15486 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 374 ∨ v 6 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d15487 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 4 ∨ v 413 ∨ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b375 : ¬ v 375 := u13x0 (d15484 v h) b6 b4 b413 b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b173 : v 173 := u10x0 (d15486 v h) (neg2 b374) b6 (neg2 b445) b550 b578 (neg2 b68) (neg2 b63) (neg2 b10) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d15488 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 6 ∨ ¬ v 445 ∨ v 413 ∨ v 477 ∨ v 60 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b5 : ¬ v 5 := u5x3 (d7718 v h) (neg2 b341) (neg2 b414) (neg2 b375) (neg2 b6)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b580 : v 580 := u12x2 (d15278 v h) (neg2 b445) b477 b5 b60 (neg2 b508) b206 (neg2 b58) (neg2 b6) b59 b18 b476
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  exact u3x3 h.g35.c3101 (neg2 b580) (neg2 b61) b27

theorem d15489 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 445 ∨ v 413 ∨ v 477 ∨ v 60 ∨ ¬ v 58 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b375 : ¬ v 375 := u11x0 (d15488 v h) (neg2 b6) (neg2 b445) b413 b477 b60 (neg2 b58) (neg2 b508) b59 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b323 : ¬ v 323 := u16x0 (d15485 v h) (neg2 b17) (neg2 b287) b550 b578 (neg2 b8) b413 b477 b60 b579 b547 b475 b575 (neg2 b508) (neg2 b10) b476
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15490 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 329 ∨ ¬ v 341 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d15491 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : ¬ v 6 := u11x0 (d15489 v h) (neg2 b445) b413 b477 b60 (neg2 b58) (neg2 b508) (neg2 b10) b59 b18 b476
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b4 : v 4 := u12x1 (d15487 v h) b6 b413 b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b59 b18 b476
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b29 : ¬ v 29 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g2.c205 (neg2 b4) (neg2 b8) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b375 : ¬ v 375 := u5x0 (d15490 v h) (neg2 b4) (neg2 b8) (neg2 b329) (neg2 b341)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b173 : v 173 := u10x0 (d15486 v h) (neg2 b374) b6 (neg2 b445) b550 b578 (neg2 b68) (neg2 b63) (neg2 b10) b138
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d15492 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 418 ∨ ¬ v 20 ∨ ¬ v 335 ∨ v 445 ∨ ¬ v 341 ∨ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 378 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b43)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15493 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 3 ∨ ¬ v 281 ∨ v 477 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u8x8 (d15295 v h) b19 b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18

theorem d15494 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 6 ∨ ¬ v 281 ∨ v 477 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u9x2 (d15428 v h) (neg2 b281) (neg2 b27) b576 b477 (neg2 b58) b444 b18 b476
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b353 : ¬ v 353 := u7x0 (d15296 v h) (neg2 b19) b445 b477 (neg2 b58) b444 b476
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u6x6 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547 b550

theorem d15497 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 29 ∨ v 592 ∨ v 53 ∨ v 337 ∨ ¬ v 86 ∨ v 277 ∨ v 588 ∨ v 19 ∨ v 17 ∨ ¬ v 275 ∨ ¬ v 335 ∨ ¬ v 413 ∨ v 477 ∨ v 591 ∨ v 587 ∨ v 475 ∨ v 242 ∨ v 336 ∨ v 276 ∨ v 241 ∨ ¬ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b279 : v 279 := u7x5 (d10009 v h) b17 (neg2 b86) b280 b277 b276 (neg2 b275)
  have b339 : v 339 := u7x5 (d10080 v h) b19 (neg2 b86) b340 b337 (neg2 b335) b336
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  exact u4x4 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29) (neg2 b31)

theorem d15498 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 9 ∨ v 588 ∨ v 616 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 275 ∨ v 6 ∨ ¬ v 413 ∨ v 477 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b21 : v 21 := u9x0 (d15494 v h) b6 (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) b18 b476
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b548 : v 548 := u6x3 (d10147 v h) (neg2 b281) b18 (neg2 b86) b547 b550
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b243 : v 243 := u24x0 (d15497 v h) (neg2 b29) b592 b53 b337 (neg2 b86) b277 b588 b19 b17 (neg2 b275) (neg2 b335) (neg2 b413) b477 b591 b587 b475 b242 b336 b276 b241 (neg2 b10) b33 b476
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b97 : ¬ v 97 := u3x1 h.g13.c1187 (neg2 b243) b53
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b280 : v 280 := u7x2 (d10009 v h) b17 (neg2 b86) b277 b276 b279 (neg2 b275)
  have b340 : v 340 := u7x2 (d10080 v h) b19 (neg2 b86) b337 (neg2 b335) b339 b336
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b365 : v 365 := u4x0 (d10279 v h) (neg2 b103) b615 b616
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b16 : v 16 := u3x2 h.g24.c2189 (neg2 b413) (neg2 b317)
  exact u4x4 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21) (neg2 b24)

theorem d15499 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b413 : v 413 := u10x0 (d15491 v h) b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b59 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b375 : ¬ v 375 := u13x0 (d15492 v h) (neg2 b43) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b323 : ¬ v 323 := u10x0 (d15493 v h) (neg2 b3) (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) (neg2 b10) b18 b476
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b21 : v 21 := u9x0 (d15494 v h) b6 (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) b18 b476
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : v 173 := u17x0 (d15498 v h) (neg2 b9) b588 b616 b19 (neg2 b2) (neg2 b275) b6 (neg2 b413) b477 b444 (neg2 b68) (neg2 b63) (neg2 b10) b33 b18 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b89 : v 89 := u6x0 (d10007 v h) b280 b277 b276 b279 (neg2 b275)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b353 : v 353 := u4x0 (d10167 v h) (neg2 b89) b559 b560
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b29 : ¬ v 29 := u4x2 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b30)
  exact u5x5 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494 b29

theorem d15500 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 552 ∨ v 580 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 554 ∨ v 582 ∨ ¬ v 413 ∨ v 475 ∨ ¬ v 508 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b87 : ¬ v 87 := u5x4 (d10478 v h) b25 (neg2 b275) b554 b552
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15501 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b413 : v 413 := u10x0 (d15491 v h) b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b59 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b6 : v 6 := u11x0 (d15499 v h) b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b275 : ¬ v 275 := u11x0 (d15500 v h) b552 b580 (neg2 b6) (neg2 b27) b554 b582 (neg2 b413) b475 (neg2 b508) b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b3 : ¬ v 3 := u10x1 (d15493 v h) (neg2 b323) (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) (neg2 b10) b18 b476
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d15502 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u6x3 (d10352 v h) b445 b443 b444 (neg2 b477) (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b341 : ¬ v 341 := u14x3 (d15258 v h) (neg2 b7) (neg2 b26) (neg2 b8) (neg2 b413) (neg2 b374) b29 (neg2 b2) (neg2 b508) b206 b579 b551 b475 b476
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b27 : v 27 := u3x2 h.g35.c3117 (neg2 b582) (neg2 b335)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b20 : ¬ v 20 := u13x0 (d15265 v h) (neg2 b23) (neg2 b86) b280 (neg2 b208) b277 (neg2 b8) b438 (neg2 b275) (neg2 b3) b60 b276 (neg2 b381)
  have b44 : ¬ v 44 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b45)
  have b17 : v 17 := u13x2 (d15339 v h) (neg2 b208) b277 b44 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d6282 v h) b548 b444 b475 (neg2 b86) b547 b443 b20 b476 b19

theorem d15503 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 6 ∨ ¬ v 329 ∨ ¬ v 477 ∨ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b173 : v 173 := u10x0 (d15486 v h) (neg2 b374) b6 (neg2 b445) b550 b578 (neg2 b68) (neg2 b63) (neg2 b10) b138
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b576 : v 576 := u8x2 (d15455 v h) (neg2 b329) (neg2 b93) (neg2 b477) b443 b575 b444 b18
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15504 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ ¬ v 477 ∨ v 547 ∨ v 575 ∨ ¬ v 63 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d15505 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 289 ∨ ¬ v 86 ∨ v 409 ∨ v 397 ∨ v 614 ∨ ¬ v 2 ∨ ¬ v 375 ∨ ¬ v 51 ∨ v 474 ∨ ¬ v 20 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ v 454 ∨ v 425 ∨ v 60 ∨ ¬ v 382 ∨ v 547 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 378 ∨ v 575 ∨ v 615 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b15 : ¬ v 15 := u8x0 (d10720 v h) (neg2 b42) (neg2 b2) (neg2 b9) b474 (neg2 b21) b61 (neg2 b382)
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b410 : v 410 := u5x3 (d9726 v h) b59 (neg2 b382) b409 b15
  have b365 : ¬ v 365 := u3x1 h.g23.c2071 (neg2 b375) b15
  have b56 : v 56 := u2x1 h.g24.c2147 (neg2 b410)
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b52) (neg2 b56)
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b66 : ¬ v 66 := u3x1 h.g32.c2767 (neg2 b548) b24
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  have b291 : v 291 := u7x3 (d10024 v h) b19 (neg2 b86) b292 b289 b288 (neg2 b287)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b102 : ¬ v 102 := u4x3 (d10271 v h) b317 b614 b612
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u3x3 h.g13.c1186 (neg2 b243) (neg2 b96) b45

theorem d15506 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 409 ∨ v 397 ∨ v 614 ∨ ¬ v 2 ∨ ¬ v 375 ∨ ¬ v 51 ∨ v 474 ∨ v 6 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ v 454 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b172 : v 172 := u6x2 (d10514 v h) b69 b70 b173 (neg2 b445) (neg2 b375)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b21 : ¬ v 21 := u28x0 (d15505 v h) b289 (neg2 b86) b409 b397 b614 (neg2 b2) (neg2 b375) (neg2 b51) b474 (neg2 b20) (neg2 b445) b550 b578 b454 b425 b60 (neg2 b382) b547 (neg2 b379) (neg2 b376) (neg2 b378) b575 b615 (neg2 b63) (neg2 b10) b59 b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d15507 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 29 ∨ ¬ v 21 ∨ ¬ v 445 ∨ ¬ v 477 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d15508 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ v 60 ∨ ¬ v 508 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b477 : v 477 := u10x0 (d15501 v h) b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b413 : ¬ v 413 := u10x0 (d15502 v h) (neg2 b477) b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b18 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b374 : ¬ v 374 := u10x0 (d15503 v h) b6 (neg2 b329) (neg2 b477) b444 b60 (neg2 b68) (neg2 b63) (neg2 b10) b18
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b275 : ¬ v 275 := u10x0 (d15504 v h) (neg2 b3) (neg2 b445) b550 b578 (neg2 b477) b547 b575 (neg2 b63) (neg2 b10)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b173 : v 173 := u19x0 (d15506 v h) b409 b397 b614 (neg2 b2) (neg2 b375) (neg2 b51) b474 b6 (neg2 b445) b550 b578 b454 (neg2 b477) b60 (neg2 b63) (neg2 b10) b18 b69
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b576 : v 576 := u8x2 (d15455 v h) (neg2 b329) (neg2 b93) (neg2 b477) b443 b575 b444 b18
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b305 : ¬ v 305 := u5x0 (d15507 v h) (neg2 b29) (neg2 b21) (neg2 b445) (neg2 b477)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b90 : v 90 := u6x0 (d10063 v h) b328 b325 b324 b327 (neg2 b323)
  exact u4x4 (d10175 v h) b305 (neg2 b90) b564 b563

theorem d15509 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 6 ∨ v 417 ∨ ¬ v 445 ∨ v 550 ∨ v 578 ∨ ¬ v 477 ∨ v 60 ∨ v 547 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 63 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b3 : ¬ v 3 := u10x1 (d15504 v h) (neg2 b275) (neg2 b445) b550 b578 (neg2 b477) b547 b575 (neg2 b63) (neg2 b10)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d15510 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 3 ∨ v 450 ∨ v 29 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 287 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ v 547 ∨ ¬ v 379 ∨ v 575 ∨ ¬ v 63 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d15511 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 60 ∨ ¬ v 508 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b477 : v 477 := u10x0 (d15501 v h) b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u10x0 (d15502 v h) (neg2 b477) b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b18 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b6 : v 6 := u8x0 (d15508 v h) b444 b60 (neg2 b508) b33 b18 b69 b476
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b374 : ¬ v 374 := u13x0 (d15509 v h) (neg2 b6) b417 (neg2 b445) b550 b578 (neg2 b477) b60 b547 (neg2 b378) b575 (neg2 b63) (neg2 b10)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b21 : ¬ v 21 := u15x0 (d15510 v h) (neg2 b3) b450 b29 (neg2 b6) (neg2 b20) (neg2 b287) b550 b578 (neg2 b414) b547 (neg2 b379) b575 (neg2 b63) (neg2 b10)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10152 v h) b28 (neg2 b293) b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15512 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 27 ∨ v 17 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 475 ∨ ¬ v 508 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  exact u3x3 h.g39.c3459 (neg2 b614) (neg2 b359) b39

theorem d15513 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 323 ∨ v 6 ∨ ¬ v 413 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b173 : ¬ v 173 := u10x0 (d15512 v h) (neg2 b27) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b33 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b46 : ¬ v 46 := u4x3 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d15514 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 43 ∨ ¬ v 281 ∨ ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 35 ∨ ¬ v 21 ∨ v 612 ∨ v 548 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b36 : v 36 := u3x2 h.g39.c3456 (neg2 b614) (neg2 b341)
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b44 : ¬ v 44 := u4x3 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43)
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d15515 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 413 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b27 : v 27 := u16x0 (d15514 v h) (neg2 b43) (neg2 b281) (neg2 b275) (neg2 b341) (neg2 b35) (neg2 b21) b612 b548 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b18 b476
  have b173 : ¬ v 173 := u10x0 (d15512 v h) (neg2 b27) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b33 b476
  have b323 : v 323 := u15x1 (d15513 v h) (neg2 b27) b6 (neg2 b413) (neg2 b275) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u6x6 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547 b550

theorem d15516 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 413 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b6 : v 6 := u13x0 (d15515 v h) (neg2 b413) (neg2 b275) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : ¬ v 323 := u6x0 (d15352 v h) b584 (neg2 b275) b612 (neg2 b75) b33
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b173 : ¬ v 173 := u10x0 (d15512 v h) (neg2 b27) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b33 b476
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u6x5 (d10147 v h) (neg2 b281) b18 (neg2 b86) b548 b547
  have b45 : ¬ v 45 := u23x5 (d15340 v h) (neg2 b86) (neg2 b3) (neg2 b275) b612 b584 (neg2 b281) b477 b548 (neg2 b21) (neg2 b35) (neg2 b508) (neg2 b58) b206 b242 b241 b276 (neg2 b74) b60 b33 b59 b18 b476
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43) (neg2 b46)

theorem d15517 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b6 : v 6 := u13x0 (d15515 v h) (neg2 b413) (neg2 b275) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : ¬ v 323 := u6x0 (d15352 v h) b584 (neg2 b275) b612 (neg2 b75) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b27 : ¬ v 27 := u13x0 (d15516 v h) (neg2 b413) (neg2 b275) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b43 : ¬ v 43 := u16x1 (d15514 v h) b27 (neg2 b281) (neg2 b275) (neg2 b341) (neg2 b35) (neg2 b21) b612 b548 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b18 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u23x23 (d15340 v h) (neg2 b86) (neg2 b3) (neg2 b275) b612 b584 (neg2 b45) (neg2 b281) b477 b548 (neg2 b21) (neg2 b35) (neg2 b508) (neg2 b58) b206 b242 b241 b276 (neg2 b74) b60 b33 b59 b18 b476

theorem d15518 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b413 : ¬ v 413 := u12x0 (d15517 v h) (neg2 b275) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b17 : v 17 := u5x1 (d10477 v h) (neg2 b275) (neg2 b86) b548 b550
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  exact u3x3 h.g7.c616 (neg2 b68) (neg2 b78) b3

theorem d15519 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 614 ∨ ¬ v 375 ∨ v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b136 : ¬ v 136 := u4x1 h.g40.c3556 (neg2 b68) (neg2 b375) (neg2 b413)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b17 : v 17 := u3x2 h.g35.c3074 (neg2 b578) (neg2 b323)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d15520 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b275 : ¬ v 275 := u11x0 (d15518 v h) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b413 : ¬ v 413 := u10x0 (d15519 v h) b614 (neg2 b375) b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) b18 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b52 : ¬ v 52 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b53)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u7x7 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327 (neg2 b323)

theorem d15521 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 374 ∨ ¬ v 477 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b341 : ¬ v 341 := u14x3 (d15258 v h) (neg2 b7) (neg2 b26) (neg2 b8) (neg2 b413) (neg2 b374) b29 (neg2 b2) (neg2 b508) b206 b579 b551 b475 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b44 : ¬ v 44 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b45)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : ¬ v 86 := u13x4 (d15339 v h) (neg2 b208) b277 b17 b44 (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d15522 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 550 ∨ v 578 ∨ ¬ v 275 ∨ v 576 ∨ v 548 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u5x4 (d10482 v h) (neg2 b275) b17 b576 b578
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15523 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 477 ∨ ¬ v 21 ∨ v 576 ∨ v 548 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b413 : ¬ v 413 := u9x0 (d15521 v h) (neg2 b374) (neg2 b477) (neg2 b21) (neg2 b68) (neg2 b508) (neg2 b10) b33 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b17 : v 17 := u7x0 (d15522 v h) b550 b578 (neg2 b275) b576 b548 (neg2 b68)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d15524 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 375 ∨ ¬ v 293 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 68 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b136 : ¬ v 136 := u4x1 h.g40.c3556 (neg2 b68) (neg2 b375) (neg2 b413)
  have b8 : v 8 := u3x2 h.g24.c2185 (neg2 b413) (neg2 b293)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d15525 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 444 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b584 : v 584 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b65 : v 65 := u2x1 h.g36.c3138 (neg2 b584)
  have b37 : v 37 := u3x2 h.g36.c3144 (neg2 b584) (neg2 b63)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g4.c360 (neg2 b21) (neg2 b23) (neg2 b37) (neg2 b39)

theorem d15526 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 584 ∨ v 614 ∨ v 586 ∨ ¬ v 293 ∨ v 612 ∨ ¬ v 63 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10220 v h) b36 (neg2 b293) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15527 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 508 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b444 : v 444 := u7x0 (d15511 v h) b60 (neg2 b508) b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b477 : v 477 := u10x0 (d15520 v h) (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b374 : ¬ v 374 := u12x0 (d15523 v h) (neg2 b477) (neg2 b21) b576 b548 b60 (neg2 b68) (neg2 b508) (neg2 b10) b33 b18 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b413 : ¬ v 413 := u10x0 (d15524 v h) (neg2 b375) (neg2 b293) (neg2 b444) b60 (neg2 b68) (neg2 b508) (neg2 b10) b18 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b20 : v 20 := u8x7 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378)
  have b275 : ¬ v 275 := u7x3 (d15522 v h) b17 b550 b578 b576 b548 (neg2 b68)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b36 : v 36 := u8x0 (d15526 v h) b584 b614 b586 (neg2 b293) b612 (neg2 b63) b583
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b281 : ¬ v 281 := u7x1 (d15336 v h) (neg2 b329) b6 b576 b548 (neg2 b376) b18
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d15528 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 27 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 443 ∨ v 475 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d15529 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 414 ∨ v 413 ∨ ¬ v 34 ∨ v 411 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b38 : ¬ v 38 := u6x2 (d10931 v h) b414 b411 (neg2 b544) (neg2 b34) b413
  exact u3x3 h.g29.c2557 (neg2 b508) (neg2 b64) b38

theorem d15530 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 544 ∨ ¬ v 17 ∨ ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  exact u5x5 (d10476 v h) b3 (neg2 b275) b546 b544 (neg2 b85)

theorem d15531 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ v 62 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 376 ∨ v 475 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b462 : v 462 := u5x4 (d9937 v h) (neg2 b63) (neg2 b379) b21 b461
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b37 : ¬ v 37 := u4x1 h.g6.c542 (neg2 b34) (neg2 b50) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d15532 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 544 ∨ ¬ v 374 ∨ v 477 ∨ ¬ v 20 ∨ ¬ v 94 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 58 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : v 17 := u10x0 (d15528 v h) (neg2 b275) b477 (neg2 b27) (neg2 b93) b576 b444 b443 b475 b476
  have b21 : ¬ v 21 := u8x0 (d15530 v h) b544 (neg2 b17) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b85) (neg2 b10)
  have b329 : ¬ v 329 := u6x0 (d15436 v h) (neg2 b374) (neg2 b60) (neg2 b58) b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u5x0 (d9909 v h) (neg2 b378) b8 b426 b425
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b287 : v 287 := u19x0 (d15531 v h) b62 (neg2 b3) b21 (neg2 b17) (neg2 b275) b477 (neg2 b102) (neg2 b34) (neg2 b60) (neg2 b379) b443 (neg2 b376) b475 (neg2 b63) (neg2 b10) b33 b18 b476
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b6 : v 6 := u6x0 (d10141 v h) (neg2 b287) b546 b544 b543 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b89 : v 89 := u6x0 (d10007 v h) b280 b277 b276 b279 (neg2 b275)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  exact u4x4 (d10167 v h) b353 (neg2 b89) b559 b560

theorem d15533 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ ¬ v 30 ∨ ¬ v 353 ∨ v 21 ∨ ¬ v 374 ∨ ¬ v 27 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 376 ∨ ¬ v 380 ∨ ¬ v 63 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b37 : ¬ v 37 := u4x1 h.g6.c514 (neg2 b34) (neg2 b42) (neg2 b45)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  exact u4x4 h.g6.c515 (neg2 b34) (neg2 b38) (neg2 b42) (neg2 b46)

theorem d15534 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 477 ∨ ¬ v 60 ∨ ¬ v 58 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b329 : ¬ v 329 := u6x0 (d15436 v h) (neg2 b374) (neg2 b60) (neg2 b58) b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b17 : v 17 := u10x0 (d15528 v h) (neg2 b275) b477 (neg2 b27) (neg2 b93) b576 b444 b443 b475 b476
  have b544 : ¬ v 544 := u6x0 (d15529 v h) b414 b413 (neg2 b34) b411 (neg2 b508)
  have b21 : ¬ v 21 := u8x0 (d15530 v h) b544 (neg2 b17) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b85) (neg2 b10)
  have b3 : ¬ v 3 := u15x0 (d15532 v h) b544 (neg2 b374) b477 (neg2 b20) (neg2 b94) (neg2 b102) (neg2 b34) (neg2 b60) (neg2 b58) (neg2 b63) (neg2 b10) b33 b18 b476
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b8 : v 8 := u3x2 h.g31.c2739 (neg2 b546) (neg2 b341)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b335 : v 335 := u17x0 (d15533 v h) (neg2 b30) (neg2 b353) b21 (neg2 b374) (neg2 b27) (neg2 b102) (neg2 b34) (neg2 b60) (neg2 b379) b443 (neg2 b376) (neg2 b380) (neg2 b63) b33 b59 b18
  have b6 : v 6 := u3x2 h.g31.c2738 (neg2 b546) (neg2 b335)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  have b25 : v 25 := u5x0 (d10483 v h) (neg2 b275) b582 (neg2 b94) b580
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b22 : ¬ v 22 := u4x1 h.g3.c313 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u5x5 (d10347 v h) b22 (neg2 b353) b445 b443 b444

theorem d15535 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 544 ∨ ¬ v 21 ∨ v 477 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 443 ∨ v 475 ∨ ¬ v 10 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b17 : v 17 := u10x0 (d15528 v h) (neg2 b275) b477 (neg2 b27) (neg2 b93) b576 b444 b443 b475 b476
  exact u8x8 (d15530 v h) (neg2 b21) b544 (neg2 b17) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b85) (neg2 b10)

theorem d15536 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 544 ∨ v 546 ∨ ¬ v 21 ∨ ¬ v 323 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ v 543 ∨ v 575 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d15537 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 7 ∨ ¬ v 323 ∨ v 413 ∨ v 477 ∨ ¬ v 27 ∨ v 328 ∨ ¬ v 208 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 34 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b544 : ¬ v 544 := u6x0 (d15529 v h) b414 b413 (neg2 b34) b411 (neg2 b508)
  have b275 : ¬ v 275 := u14x0 (d15535 v h) b544 (neg2 b21) b477 (neg2 b27) (neg2 b20) (neg2 b93) (neg2 b85) b576 b444 b443 b475 (neg2 b10) b476
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b17 : v 17 := u12x0 (d15536 v h) b544 b546 (neg2 b21) (neg2 b323) (neg2 b93) (neg2 b85) b576 b444 b543 b575 (neg2 b10)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u7x7 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327 (neg2 b323)

theorem d15539 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 179 ∨ ¬ v 7 ∨ ¬ v 323 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 177 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20) (neg2 b23)

theorem d15540 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 544 ∨ v 325 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 375 ∨ ¬ v 341 ∨ v 328 ∨ ¬ v 208 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 444 ∨ ¬ v 60 ∨ v 543 ∨ v 443 ∨ v 324 ∨ v 81 ∨ ¬ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b88 : v 88 := u9x4 (d13005 v h) (neg2 b10) b81 (neg2 b25) b263 (neg2 b17) b258 (neg2 b3) (neg2 b60)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b327 : v 327 := u7x5 (d10066 v h) b33 (neg2 b88) b328 b325 b324 (neg2 b323)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : ¬ v 5 := u4x0 h.g1.c154 (neg2 b7) (neg2 b51) (neg2 b52)
  exact u3x3 h.g23.c2066 (neg2 b375) (neg2 b335) b5

theorem d15541 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 60 ∨ ¬ v 58 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u10x0 (d15534 v h) b477 (neg2 b60) (neg2 b58) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b21 : ¬ v 21 := u18x0 (d15537 v h) (neg2 b7) (neg2 b323) b413 b477 (neg2 b27) b328 (neg2 b208) (neg2 b93) (neg2 b85) (neg2 b34) b576 b444 (neg2 b58) (neg2 b508) (neg2 b10) b59 b476
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : v 17 := u11x0 (d15539 v h) b179 (neg2 b7) (neg2 b323) (neg2 b20) (neg2 b93) b177 b576 b444 (neg2 b58) (neg2 b57)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b544 : ¬ v 544 := u6x0 (d15529 v h) b414 b413 (neg2 b34) b411 (neg2 b508)
  have b3 : ¬ v 3 := u19x0 (d15540 v h) b544 b325 (neg2 b17) (neg2 b25) (neg2 b375) (neg2 b341) b328 (neg2 b208) (neg2 b173) (neg2 b85) b444 (neg2 b60) b543 b443 b324 b81 (neg2 b10) b33
  have b327 : v 327 := u7x5 (d10068 v h) b3 (neg2 b85) b328 b325 b324 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b5 : ¬ v 5 := u4x0 h.g1.c154 (neg2 b7) (neg2 b51) (neg2 b52)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  exact u5x5 (d8259 v h) b54 b49 (neg2 b97) (neg2 b305) b11

theorem d15542 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 17 ∨ ¬ v 287 ∨ ¬ v 477 ∨ v 280 ∨ ¬ v 208 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 60 ∨ ¬ v 58 ∨ v 276 ∨ v 81 ∨ ¬ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b96 : ¬ v 96 := u5x0 (d4828 v h) (neg2 b208) (neg2 b5) (neg2 b173) (neg2 b7)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b3 : v 3 := u7x0 (d10011 v h) (neg2 b85) b280 b277 b276 b279 (neg2 b275)
  have b88 : ¬ v 88 := u7x1 (d10012 v h) b33 b280 b277 b276 b279 (neg2 b275)
  exact u9x9 (d13005 v h) (neg2 b10) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)

theorem d15543 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 323 ∨ v 544 ∨ ¬ v 17 ∨ ¬ v 293 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 378 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  exact u3x3 h.g31.c2736 (neg2 b546) (neg2 b323) b3

theorem d15544 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 375 ∨ v 544 ∨ v 78 ∨ ¬ v 578 ∨ ¬ v 293 ∨ v 297 ∨ ¬ v 20 ∨ ¬ v 102 ∨ v 345 ∨ ¬ v 208 ∨ ¬ v 85 ∨ ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 77 ∨ v 294 ∨ v 342 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b295 : ¬ v 295 := u3x0 h.g16.c1441 (neg2 b58) b7
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b298 : v 298 := u7x2 (d10032 v h) b8 (neg2 b85) b295 (neg2 b293) b297 b294
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  have b36 : v 36 := u3x2 h.g17.c1466 (neg2 b298) (neg2 b102)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  exact u6x6 (d9828 v h) b78 (neg2 b77) b168 b169 b167 b50

theorem d15545 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b77 : v 77 := u2x0 h.g18.c1656 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b60 : v 60 := u6x0 (d15527 v h) (neg2 b508) b33 b18 b69 b476
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b477 : v 477 := u9x0 (d15541 v h) (neg2 b60) (neg2 b58) (neg2 b508) (neg2 b10) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b17 : v 17 := u4x0 (d11251 v h) (neg2 b445) (neg2 b578) (neg2 b58)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b544 : ¬ v 544 := u6x0 (d15529 v h) b414 b413 (neg2 b34) b411 (neg2 b508)
  have b374 : ¬ v 374 := u14x0 (d15542 v h) (neg2 b17) (neg2 b287) (neg2 b477) b280 (neg2 b208) (neg2 b173) (neg2 b85) (neg2 b60) (neg2 b58) b276 b81 (neg2 b10) b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b8 : v 8 := u19x0 (d15544 v h) (neg2 b375) b544 b78 (neg2 b578) (neg2 b293) b297 (neg2 b20) (neg2 b102) b345 (neg2 b208) (neg2 b85) (neg2 b34) (neg2 b58) (neg2 b77) b294 b342 b59 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b6 : v 6 := u6x0 (d10141 v h) (neg2 b287) b546 b544 b543 (neg2 b85)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b30)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  exact u6x6 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94) b580

theorem d15546 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 509 ∨ v 444 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 507 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d15547 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 586 ∨ v 37 ∨ v 614 ∨ ¬ v 275 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15548 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 137 ∨ ¬ v 58 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  exact u4x4 (d10389 v h) b2 b137 b136 b138

theorem d15549 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 29 ∨ v 398 ∨ ¬ v 36 ∨ v 394 ∨ ¬ v 58 ∨ ¬ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44) (neg2 b45)

theorem d15550 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 444 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b445 : v 445 := u11x0 (d15546 v h) b509 b444 b477 (neg2 b58) b60 b508 (neg2 b10) b507 b18 b476
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b2 : ¬ v 2 := u11x0 (d15549 v h) (neg2 b34) (neg2 b26) (neg2 b8) (neg2 b29) b398 (neg2 b36) b394 (neg2 b58) (neg2 b10) b59
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b42)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d15551 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 509 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  exact u9x9 (d15242 v h) (neg2 b509) b207 (neg2 b26) b580 b29 (neg2 b2) (neg2 b68) b33 b476

theorem d15552 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b509 : v 509 := u11x0 (d15550 v h) b444 b477 (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18 b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b445 : ¬ v 445 := u9x0 (d15551 v h) (neg2 b509) b477 (neg2 b58) b60 b33 b18 b69 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d15553 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 614 ∨ ¬ v 347 ∨ ¬ v 275 ∨ ¬ v 444 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d15554 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 586 ∨ v 614 ∨ ¬ v 275 ∨ ¬ v 61 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15556 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ v 509 ∨ v 477 ∨ v 475 ∨ v 508 ∨ v 507 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : v 586 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d15557 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 586 ∨ ¬ v 29 ∨ v 614 ∨ ¬ v 374 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  exact u2x2 h.g29.c2585 (neg2 b514) b49

theorem d15558 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 347 ∨ ¬ v 374 ∨ ¬ v 444 ∨ ¬ v 10 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u8x8 (d11293 v h) b19 b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70

theorem d15559 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 608 ∨ v 580 ∨ v 207 ∨ v 610 ∨ v 582 ∨ ¬ v 275 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b101 : ¬ v 101 := u5x4 (d10488 v h) b25 (neg2 b275) b610 b608
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15560 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 544 ∨ ¬ v 29 ∨ ¬ v 275 ∨ ¬ v 61 ∨ v 477 ∨ v 475 ∨ v 60 ∨ ¬ v 10 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  exact u5x5 (d10476 v h) b3 (neg2 b275) b546 b544 (neg2 b85)

theorem d15561 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 207 ∨ v 25 ∨ v 610 ∨ v 582 ∨ ¬ v 275 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d15562 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 8 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 398 ∨ ¬ v 36 ∨ v 394 ∨ ¬ v 58 ∨ ¬ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b44 : ¬ v 44 := u4x3 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d15563 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 8 ∨ ¬ v 35 ∨ v 398 ∨ v 509 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 507 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b43 : ¬ v 43 := u11x0 (d15562 v h) (neg2 b27) (neg2 b8) (neg2 b35) (neg2 b29) b398 (neg2 b36) b394 (neg2 b58) (neg2 b10) b59
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d15564 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b8 : v 8 := u13x0 (d15557 v h) b586 (neg2 b29) b614 (neg2 b374) (neg2 b61) (neg2 b341) (neg2 b58) b60 b508 (neg2 b10) b33 b59
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b3 : v 3 := u11x0 (d15560 v h) b544 (neg2 b29) (neg2 b275) (neg2 b61) b477 b475 b60 (neg2 b10) b18 b476
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u13x0 (d15563 v h) (neg2 b8) (neg2 b35) b398 b509 b477 (neg2 b58) b60 b508 (neg2 b10) b507 b59 b476
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d15565 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 85 ∨ ¬ v 34 ∨ ¬ v 413 ∨ v 546 ∨ v 8 ∨ ¬ v 509 ∨ ¬ v 58 ∨ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d15566 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 509 ∨ ¬ v 375 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b544 : v 544 := u10x0 (d15565 v h) (neg2 b85) (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b17 : ¬ v 17 := u4x0 h.g4.c367 (neg2 b20) (neg2 b41) (neg2 b44)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u7x7 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327 (neg2 b323)

theorem d15567 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 41 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 299 ∨ v 614 ∨ v 586 ∨ ¬ v 7 ∨ ¬ v 323 ∨ ¬ v 61 ∨ v 526 ∨ ¬ v 58 ∨ v 603 ∨ v 547 ∨ v 575 ∨ ¬ v 10 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b100 : ¬ v 100 := u6x2 (d10262 v h) b21 (neg2 b299) b604 b603 b606
  have b93 : ¬ v 93 := u6x5 (d10206 v h) b21 (neg2 b299) b576 b578 b575
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  exact u6x6 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5 b178

theorem d15568 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 52 ∨ ¬ v 509 ∨ ¬ v 375 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b8 : v 8 := u11x0 (d15566 v h) (neg2 b509) (neg2 b375) (neg2 b68) (neg2 b444) b477 (neg2 b58) b60 b33 b18 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b3 : ¬ v 3 := u18x0 (d15567 v h) (neg2 b41) b63 (neg2 b20) (neg2 b8) (neg2 b299) b614 b586 (neg2 b7) (neg2 b323) (neg2 b61) b526 (neg2 b58) b603 b547 b575 (neg2 b10) b583
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b136 : ¬ v 136 := u4x1 h.g40.c3556 (neg2 b68) (neg2 b375) (neg2 b413)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b43 : ¬ v 43 := u4x3 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b41)
  have b325 : v 325 := u7x3 (d10068 v h) b3 (neg2 b85) b328 b324 b327 (neg2 b323)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b1 : v 1 := u3x2 h.g19.c1678 (neg2 b325) (neg2 b58)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d15569 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b444 : v 444 := u8x0 (d15552 v h) b477 (neg2 b58) b60 b33 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b374 : ¬ v 374 := u11x0 (d15564 v h) (neg2 b61) b477 (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b8 : v 8 := u11x0 (d15566 v h) (neg2 b509) (neg2 b375) (neg2 b68) (neg2 b444) b477 (neg2 b58) b60 b33 b18 b476
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b52 : ¬ v 52 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b53)
  have b20 : ¬ v 20 := u13x0 (d15568 v h) b52 (neg2 b509) (neg2 b375) (neg2 b68) (neg2 b444) b477 (neg2 b58) b60 (neg2 b10) b33 b18 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u6x2 (d10516 v h) b69 b70 b173 (neg2 b444) (neg2 b375)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b63 : v 63 := u15x0 (d15365 v h) (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b33 b476
  have b580 : v 580 := u9x3 (d15242 v h) (neg2 b509) b207 (neg2 b26) b29 (neg2 b2) (neg2 b68) b33 b476
  exact u3x3 h.g35.c3103 (neg2 b580) (neg2 b63) b29

theorem d15570 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 275 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  exact u10x10 (d15504 v h) (neg2 b275) (neg2 b3) (neg2 b445) b550 b578 (neg2 b477) b547 b575 (neg2 b63) (neg2 b10)

theorem d15571 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 374 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 377 ∨ v 443 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b5 : v 5 := u7x1 (d15167 v h) (neg2 b374) b21 b443 b508 b444 b33
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  exact u4x4 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49) (neg2 b51)

theorem d15572 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 444 ∨ ¬ v 477 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 373 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b426 : ¬ v 426 := u8x0 (d15570 v h) (neg2 b275) b444 (neg2 b477) b60 (neg2 b10) b33 b18
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b20 : ¬ v 20 := u11x0 (d15571 v h) (neg2 b8) (neg2 b374) b444 (neg2 b477) (neg2 b377) b443 b60 b508 (neg2 b10) b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b63 : v 63 := u13x0 (d15393 v h) (neg2 b8) (neg2 b7) (neg2 b26) (neg2 b25) b525 b517 (neg2 b3) b513 (neg2 b2) (neg2 b378) (neg2 b376) b33
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15573 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 509 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 10 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d15574 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 8 ∨ v 385 ∨ ¬ v 29 ∨ v 397 ∨ ¬ v 36 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b50) (neg2 b53)

theorem d15575 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 8 ∨ v 385 ∨ ¬ v 509 ∨ ¬ v 477 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 376 ∨ ¬ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b7 : ¬ v 7 := u12x0 (d15574 v h) (neg2 b34) (neg2 b26) (neg2 b8) b385 (neg2 b29) b397 (neg2 b36) (neg2 b379) (neg2 b376) (neg2 b10) b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : ¬ v 53 := u4x3 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15576 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : ¬ v 374 := u15x0 (d15572 v h) b444 (neg2 b477) b607 b579 (neg2 b379) b411 (neg2 b378) (neg2 b377) b60 b508 (neg2 b10) b33 b373 b18
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b8 : v 8 := u9x0 (d15573 v h) (neg2 b509) b444 (neg2 b477) (neg2 b378) (neg2 b377) b60 (neg2 b10) b18
  have b281 : ¬ v 281 := u10x0 (d15575 v h) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) (neg2 b10) b59
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b20 : v 20 := u3x2 h.g26.c2311 (neg2 b445) (neg2 b293)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d15577 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ v 509 ∨ ¬ v 414 ∨ v 508 ∨ ¬ v 10 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : v 586 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b37) (neg2 b39)

theorem d15578 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ ¬ v 52 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b17 : v 17 := u8x1 (d11293 v h) b19 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d15579 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 347 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ v 386 ∨ v 490 ∨ ¬ v 52 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 579 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b27 : ¬ v 27 := u17x0 (d15578 v h) (neg2 b3) (neg2 b20) (neg2 b35) (neg2 b34) (neg2 b374) b550 b578 (neg2 b52) (neg2 b444) (neg2 b477) (neg2 b377) b60 (neg2 b10) b33 b70 b69
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : ¬ v 42 := u4x2 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b43)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : v 28 := u6x0 (d10208 v h) (neg2 b293) b582 b579 (neg2 b94) b580
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  exact u4x4 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28) (neg2 b31)

theorem d15580 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 347 ∨ ¬ v 374 ∨ ¬ v 426 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b3 : ¬ v 3 := u20x0 (d15579 v h) (neg2 b20) (neg2 b35) (neg2 b34) (neg2 b347) (neg2 b374) b550 b578 b386 b490 (neg2 b52) (neg2 b444) (neg2 b477) b579 (neg2 b377) b60 (neg2 b10) b33 b70 b69
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b17 : ¬ v 17 := u4x0 h.g4.c395 (neg2 b20) (neg2 b49) (neg2 b52)
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : v 280 := u7x2 (d10011 v h) b3 (neg2 b85) b277 b276 b279 (neg2 b275)
  exact u3x3 h.g15.c1331 (neg2 b280) (neg2 b102) b33

theorem d15581 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 35 ∨ v 390 ∨ ¬ v 34 ∨ ¬ v 25 ∨ ¬ v 7 ∨ ¬ v 426 ∨ ¬ v 477 ∨ ¬ v 377 ∨ v 60 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : ¬ v 5 := u4x0 h.g1.c154 (neg2 b7) (neg2 b51) (neg2 b52)
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d15582 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 207 ∨ v 62 ∨ v 586 ∨ v 390 ∨ v 614 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 275 ∨ ¬ v 426 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 579 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b27 : ¬ v 27 := u13x0 (d15581 v h) (neg2 b3) b62 (neg2 b35) b390 (neg2 b34) (neg2 b25) (neg2 b7) (neg2 b426) (neg2 b477) (neg2 b377) b60 b59
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : ¬ v 42 := u4x2 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b43)
  have b37 : ¬ v 37 := u4x1 h.g6.c519 (neg2 b35) (neg2 b43) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15583 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 8 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b477 : v 477 := u7x0 (d15569 v h) (neg2 b58) b60 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b444 : v 444 := u9x0 (d15576 v h) (neg2 b477) (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b20 : ¬ v 20 := u14x0 (d15580 v h) (neg2 b35) (neg2 b34) (neg2 b347) (neg2 b374) (neg2 b426) (neg2 b444) (neg2 b477) (neg2 b58) b60 (neg2 b10) b33 b18 b69
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b3 : ¬ v 3 := u21x0 (d15582 v h) b207 b62 b586 b390 b614 (neg2 b34) (neg2 b7) (neg2 b275) (neg2 b426) (neg2 b61) (neg2 b477) b579 (neg2 b379) b475 (neg2 b377) b60 (neg2 b10) b33 b59 b476
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35)
  exact u3x3 h.g39.c3443 (neg2 b612) (neg2 b65) b39

theorem d15584 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 20 ∨ v 389 ∨ v 614 ∨ v 586 ∨ ¬ v 509 ∨ ¬ v 375 ∨ v 550 ∨ v 578 ∨ v 8 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 547 ∨ v 575 ∨ v 60 ∨ ¬ v 10 ∨ v 583 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b53 : ¬ v 53 := u16x3 (d15373 v h) b8 (neg2 b36) b425 b389 b614 b586 (neg2 b509) b6 (neg2 b2) (neg2 b378) (neg2 b377) b60 (neg2 b61) b583 b59
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b35 : ¬ v 35 := u8x2 (d14895 v h) b281 (neg2 b377) (neg2 b378) b6 (neg2 b36) b8 b60
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b37 : v 37 := u7x1 (d15372 v h) b35 (neg2 b299) b614 b586 (neg2 b61) b583
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  exact u13x13 (d15408 v h) b21 b548 b550 b578 b614 (neg2 b509) (neg2 b375) (neg2 b477) b547 b575 (neg2 b444) b70 b69

theorem d15585 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 608 ∨ v 580 ∨ v 207 ∨ v 610 ∨ v 582 ∨ ¬ v 509 ∨ v 206 ∨ ¬ v 477 ∨ v 607 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b317 : ¬ v 317 := u4x2 (d12327 v h) (neg2 b477) (neg2 b509) (neg2 b37)
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b101 : ¬ v 101 := u5x3 (d10263 v h) b317 b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15586 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 509 ∨ ¬ v 375 ∨ v 8 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b27 : ¬ v 27 := u22x0 (d15584 v h) (neg2 b20) b389 b614 b586 (neg2 b509) (neg2 b375) b550 b578 b8 (neg2 b444) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b377) b547 b575 b60 (neg2 b10) b583 b70 b69
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b37 : ¬ v 37 := u11x0 (d15585 v h) b608 b580 b207 b610 b582 (neg2 b509) b206 (neg2 b477) b607 b579
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b41) (neg2 b43)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  exact u7x7 (d15336 v h) (neg2 b329) (neg2 b281) b6 b576 b548 (neg2 b376) b18

theorem d15587 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 614 ∨ v 586 ∨ ¬ v 509 ∨ ¬ v 61 ∨ ¬ v 477 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b37 : v 37 := u7x1 (d15372 v h) b35 (neg2 b299) b614 b586 (neg2 b61) b583
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b102 : ¬ v 102 := u5x4 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d15588 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b477 : v 477 := u7x0 (d15569 v h) (neg2 b58) b60 b33 b18 b69 b476
  have b444 : v 444 := u9x0 (d15576 v h) (neg2 b477) (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b374 : ¬ v 374 := u8x0 (d15583 v h) b8 (neg2 b58) b60 b33 b18 b69 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b20 : ¬ v 20 := u16x0 (d15586 v h) (neg2 b509) (neg2 b375) b8 (neg2 b444) (neg2 b477) b607 b579 (neg2 b379) (neg2 b378) (neg2 b377) b60 (neg2 b10) b33 b18 b69
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b6 : v 6 := u8x4 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) (neg2 b36) b8 b60
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  exact u2x2 h.g28.c2478 (neg2 b489) b43

theorem d15589 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ v 614 ∨ ¬ v 374 ∨ ¬ v 347 ∨ ¬ v 8 ∨ ¬ v 444 ∨ v 525 ∨ ¬ v 378 ∨ ¬ v 10 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b586 : v 586 := u6x1 (d15554 v h) b35 b614 (neg2 b275) (neg2 b61) b33
  exact u3x3 h.g36.c3160 (neg2 b586) (neg2 b347) b37

theorem d15590 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 614 ∨ ¬ v 374 ∨ v 509 ∨ ¬ v 8 ∨ ¬ v 444 ∨ v 525 ∨ v 411 ∨ ¬ v 378 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b3 : ¬ v 3 := u13x0 (d15589 v h) (neg2 b20) b614 (neg2 b374) (neg2 b347) (neg2 b8) (neg2 b444) b525 (neg2 b378) (neg2 b10) b33 b70 b69
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d15591 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 20 ∨ v 614 ∨ ¬ v 275 ∨ ¬ v 347 ∨ ¬ v 8 ∨ ¬ v 61 ∨ ¬ v 10 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b586 : v 586 := u6x1 (d15554 v h) b35 b614 (neg2 b275) (neg2 b61) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b36 : ¬ v 36 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b37)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15592 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 295 ∨ v 28 ∨ v 20 ∨ ¬ v 374 ∨ ¬ v 444 ∨ ¬ v 293 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b172 : v 172 := u6x2 (d10515 v h) b69 b70 b173 (neg2 b444) (neg2 b374)
  have b86 : ¬ v 86 := u7x1 (d10031 v h) b20 b298 b295 (neg2 b293) b297 b294
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d15593 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 349 ∨ ¬ v 347 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 591 ∨ v 563 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b104 : ¬ v 104 := u5x2 (d10288 v h) b52 (neg2 b293) b620 b619
  have b97 : ¬ v 97 := u5x2 (d10232 v h) b52 (neg2 b293) b592 b591
  have b90 : ¬ v 90 := u5x2 (d10176 v h) b52 (neg2 b293) b564 b563
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d15594 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 610 ∨ v 582 ∨ v 28 ∨ v 207 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 607 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15595 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 20 ∨ v 614 ∨ ¬ v 45 ∨ v 349 ∨ ¬ v 25 ∨ ¬ v 374 ∨ ¬ v 347 ∨ ¬ v 8 ∨ ¬ v 444 ∨ ¬ v 293 ∨ v 607 ∨ v 591 ∨ v 579 ∨ v 563 ∨ v 619 ∨ ¬ v 10 ∨ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b41 : ¬ v 41 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b45)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b36 : v 36 := u9x0 (d15592 v h) b295 b28 b20 (neg2 b374) (neg2 b444) (neg2 b293) b70 b69
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  exact u9x9 (d15593 v h) b51 b52 b349 (neg2 b347) (neg2 b61) (neg2 b293) b591 b563 b619

theorem d15596 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 8 ∨ ¬ v 477 ∨ ¬ v 58 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b444 : v 444 := u9x0 (d15576 v h) (neg2 b477) (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b614 : ¬ v 614 := u11x0 (d15397 v h) (neg2 b8) (neg2 b7) (neg2 b45) b410 (neg2 b347) b509 b508 (neg2 b382) b60 b59
  have b20 : ¬ v 20 := u15x0 (d15590 v h) b614 (neg2 b374) b509 (neg2 b8) (neg2 b444) b525 b411 (neg2 b378) b60 b508 (neg2 b10) b33 b18 b69
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b35 : v 35 := u9x0 (d15591 v h) b20 b614 (neg2 b275) (neg2 b347) (neg2 b8) (neg2 b61) (neg2 b10) b33
  have b3 : ¬ v 3 := u20x0 (d15595 v h) b20 b614 (neg2 b45) b349 (neg2 b25) (neg2 b374) (neg2 b347) (neg2 b8) (neg2 b444) (neg2 b293) b607 b591 b579 b563 b619 (neg2 b10) b33 b70 b69
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d15597 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b477 : v 477 := u7x0 (d15569 v h) (neg2 b58) b60 b33 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b444 : v 444 := u9x0 (d15576 v h) (neg2 b477) (neg2 b58) b60 b508 (neg2 b10) b33 b59 b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b8 : v 8 := u7x0 (d15588 v h) (neg2 b58) b60 b33 b18 b69 b476
  have b509 : v 509 := u10x0 (d15596 v h) (neg2 b8) (neg2 b477) (neg2 b58) b60 b508 (neg2 b10) b33 b18 b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b281 : ¬ v 281 := u10x0 (d15575 v h) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) (neg2 b10) b59
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u18x3 (d15567 v h) (neg2 b3) (neg2 b41) b63 (neg2 b8) (neg2 b299) b614 b586 (neg2 b7) (neg2 b323) (neg2 b61) b526 (neg2 b58) b603 b547 b575 (neg2 b10) b583
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d15598 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 422 ∨ ¬ v 335 ∨ ¬ v 44 ∨ v 477 ∨ v 475 ∨ ¬ v 377 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 507 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15599 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 477 ∨ v 444 ∨ ¬ v 377 ∨ v 63 ∨ v 75 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b509 : v 509 := u12x0 (d15598 v h) b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 (neg2 b10) b507 b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  exact u2x2 h.g29.c2582 (neg2 b513) b41

theorem d15600 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b173 : ¬ v 173 := u2x0 h.g41.c3886 (neg2 b241)
  have b137 : ¬ v 137 := u2x0 h.g41.c3798 (neg2 b241)
  have b172 : ¬ v 172 := u2x0 h.g41.c3878 (neg2 b241)
  have b73 : v 73 := u3x0 (d10327 v h) b172 b173
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  exact u4x4 (d10470 v h) (neg2 b73) b18 b137 b136

theorem d15601 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 8 ∨ v 477 ∨ v 612 ∨ v 584 ∨ v 556 ∨ v 75 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 241 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b374 : v 374 := u3x1 (d8150 v h) b75 b375
  have b558 : ¬ v 558 := u3x0 h.g33.c2863 (neg2 b347) b37
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b88 : ¬ v 88 := u5x4 (d10479 v h) (neg2 b275) b33 b558 b556
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b242 : ¬ v 242 := u2x0 h.g13.c1174 b88
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15602 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 375 ∨ ¬ v 299 ∨ ¬ v 8 ∨ v 477 ∨ ¬ v 378 ∨ v 444 ∨ ¬ v 377 ∨ v 75 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b5 : v 5 := u6x0 (d15168 v h) b21 b508 b75 b444 b33
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15603 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 612 ∨ ¬ v 378 ∨ v 584 ∨ v 556 ∨ v 63 ∨ v 61 ∨ v 75 ∨ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b425 : ¬ v 425 := u12x0 (d15599 v h) b477 b444 (neg2 b377) b63 b75 b60 b508 (neg2 b10) b33 b18 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b509 : v 509 := u12x0 (d15601 v h) (neg2 b8) b477 b612 b584 b556 b75 b508 (neg2 b10) b33 b241 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b20 : ¬ v 20 := u16x0 (d15602 v h) (neg2 b7) (neg2 b375) (neg2 b299) (neg2 b8) b477 (neg2 b378) b444 (neg2 b377) b75 b60 b508 (neg2 b10) b33 b18 b476
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b3 : ¬ v 3 := u4x0 h.g3.c255 (neg2 b8) (neg2 b41) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15604 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b555 : ¬ v 555 := u2x0 (d8440 v h) b33
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : ¬ v 58 := u6x0 (d15597 v h) b60 b33 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b75 : ¬ v 75 := u5x1 (d10407 v h) b33 b68 b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b579 : ¬ v 579 := u2x0 h.g35.c3087 (neg2 b81)
  have b607 : ¬ v 607 := u2x0 h.g38.c3384 (neg2 b81)
  have b477 : v 477 := u15x0 (d15603 v h) b612 (neg2 b378) b584 b556 b63 b61 b75 b60 b508 (neg2 b10) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u15x0 (d15572 v h) b444 (neg2 b477) b607 b579 (neg2 b379) b411 (neg2 b378) (neg2 b377) b60 b508 (neg2 b10) b33 b373 b18
  have b375 : v 375 := u3x2 (d8150 v h) b75 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b8 : v 8 := u9x0 (d15573 v h) (neg2 b509) b444 (neg2 b477) (neg2 b378) (neg2 b377) b60 (neg2 b10) b18
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b242 : v 242 := u7x5 (d10534 v h) (neg2 b299) (neg2 b81) b37 b241 b614 b586
  exact u2x2 h.g13.c1174 (neg2 b242) b88

theorem d15605 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 374 ∨ ¬ v 347 ∨ ¬ v 93 ∨ v 547 ∨ v 443 ∨ v 575 ∨ ¬ v 381 ∨ v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 75 ∨ v 508 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u7x1 (d15167 v h) (neg2 b374) b21 b443 b508 b444 b33
  have b19 : v 19 := u10x8 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b21 b444 (neg2 b75)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d15606 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 275 ∨ v 477 ∨ ¬ v 93 ∨ v 443 ∨ v 475 ∨ v 576 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b27 : ¬ v 27 := u10x3 (d15528 v h) b17 (neg2 b275) b477 (neg2 b93) b576 b444 b443 b475 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u5x5 (d10366 v h) (neg2 b335) b27 b477 b476 b475

theorem d15607 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 8 ∨ v 477 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : v 21 := u15x0 (d15605 v h) (neg2 b374) (neg2 b347) (neg2 b93) b547 b443 b575 (neg2 b381) b548 b576 b444 (neg2 b75) b508 b33 b59
  have b17 : v 17 := u9x0 (d15606 v h) (neg2 b275) b477 (neg2 b93) b443 b475 b576 b444 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b544 : v 544 := u5x3 (d10476 v h) b3 (neg2 b275) b546 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b22 : ¬ v 22 := u4x3 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b600 : v 600 := u5x3 (d10486 v h) b3 (neg2 b275) b602 (neg2 b99)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b66 : v 66 := u2x1 h.g37.c3312 (neg2 b600)
  exact u5x5 (d10421 v h) (neg2 b66) b16 b414 b413 b411

theorem d15608 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 78 ∨ v 158 ∨ v 143 ∨ ¬ v 102 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 8 ∨ v 148 ∨ ¬ v 58 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : v 346 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b36 : v 36 := u3x2 h.g21.c1838 (neg2 b346) (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b2 : ¬ v 2 := u12x9 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) b18 b148
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  exact u2x2 h.g9.c787 (neg2 b142) b11

theorem d15609 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 548 ∨ v 576 ∨ v 444 ∨ v 342 ∨ v 324 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b509 : v 509 := u17x0 (d15607 v h) b8 b477 (neg2 b93) (neg2 b85) (neg2 b68) b548 b576 b444 (neg2 b75) (neg2 b73) b508 (neg2 b10) b33 b59 b18 b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b346 : ¬ v 346 := u14x0 (d15608 v h) b78 b158 b143 (neg2 b102) (neg2 b7) (neg2 b20) b8 b148 (neg2 b58) (neg2 b75) (neg2 b73) (neg2 b57) b18
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u7x3 (d12003 v h) (neg2 b323) b576 b444 b575 b19 (neg2 b93)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  exact u7x7 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327 (neg2 b323)

theorem d15610 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 8 ∨ ¬ v 341 ∨ ¬ v 93 ∨ ¬ v 58 ∨ v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 75 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b21 : v 21 := u15x0 (d15605 v h) (neg2 b374) (neg2 b347) (neg2 b93) b547 b443 b575 (neg2 b381) b548 b576 b444 (neg2 b75) b508 b33 b59
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d15611 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 173 ∨ v 177 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 548 ∨ v 576 ∨ v 444 ∨ v 342 ∨ v 324 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b8 : v 8 := u19x0 (d15609 v h) b477 (neg2 b173) (neg2 b85) (neg2 b68) b548 b576 b444 b342 b324 (neg2 b75) (neg2 b73) (neg2 b57) b508 (neg2 b10) b33 b59 b18 b476
  have b509 : v 509 := u14x0 (d15610 v h) (neg2 b8) (neg2 b341) (neg2 b93) (neg2 b58) b548 b576 b444 (neg2 b75) b508 (neg2 b10) b33 b59 b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b17 : v 17 := u11x0 (d15539 v h) b179 (neg2 b7) (neg2 b323) (neg2 b20) (neg2 b93) b177 b576 b444 (neg2 b58) (neg2 b57)
  exact u4x4 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25) (neg2 b27)

theorem d15613 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 45 ∨ v 413 ∨ v 386 ∨ v 402 ∨ v 414 ∨ ¬ v 376 ∨ v 411 ∨ ¬ v 380 ∨ ¬ v 60 ∨ ¬ v 10 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b42 : ¬ v 42 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d15614 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 374 ∨ ¬ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 81 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 10 ∨ v 33 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : v 280 := u14x4 (d15542 v h) (neg2 b374) (neg2 b17) (neg2 b287) (neg2 b477) (neg2 b208) (neg2 b173) (neg2 b85) (neg2 b60) (neg2 b58) b276 b81 (neg2 b10) b33
  exact u3x3 h.g15.c1331 (neg2 b280) (neg2 b102) b33

theorem d15615 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 414 ∨ ¬ v 477 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 81 ∨ ¬ v 58 ∨ v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b20 : v 20 := u11x9 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 (neg2 b93)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b21 : v 21 := u15x0 (d15605 v h) (neg2 b374) (neg2 b347) (neg2 b93) b547 b443 b575 (neg2 b381) b548 b576 b444 (neg2 b75) b508 b33 b59
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b544 : ¬ v 544 := u12x0 (d15613 v h) (neg2 b45) b413 b386 b402 b414 (neg2 b376) b411 (neg2 b380) (neg2 b60) (neg2 b10) b59
  have b546 : v 546 := u6x2 (d13319 v h) b8 b544 (neg2 b293) (neg2 b378) (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b36 : v 36 := u12x0 (d15614 v h) (neg2 b374) (neg2 b477) (neg2 b173) (neg2 b85) b81 (neg2 b58) b444 (neg2 b60) (neg2 b10) b33 b241
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : ¬ v 27 := u7x3 (d13191 v h) b578 (neg2 b445) (neg2 b477) b575 (neg2 b93) b576
  exact u3x3 h.g28.c2437 (neg2 b477) (neg2 b287) b27

theorem d15616 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 20 ∨ ¬ v 375 ∨ ¬ v 36 ∨ ¬ v 299 ∨ ¬ v 93 ∨ v 443 ∨ v 575 ∨ ¬ v 381 ∨ v 576 ∨ v 444 ∨ v 508 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c45 (neg2 b13) (neg2 b19) (neg2 b23)
  exact u7x7 (d15166 v h) (neg2 b375) b35 b5 b443 b508 b444 b33

theorem d15617 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 93 ∨ v 575 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : ¬ v 27 := u7x3 (d13191 v h) b578 (neg2 b445) (neg2 b477) b575 (neg2 b93) b576
  exact u3x3 h.g28.c2437 (neg2 b477) (neg2 b287) b27

theorem d15618 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 375 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 299 ∨ ¬ v 293 ∨ v 207 ∨ ¬ v 93 ∨ v 607 ∨ v 579 ∨ v 443 ∨ ¬ v 378 ∨ v 575 ∨ ¬ v 381 ∨ ¬ v 85 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ v 508 ∨ ¬ v 10 ∨ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b21 : v 21 := u14x0 (d15616 v h) (neg2 b20) (neg2 b375) (neg2 b36) (neg2 b299) (neg2 b93) b443 b575 (neg2 b381) b576 b444 b508 b33 b59
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b544 : v 544 := u9x2 (d15543 v h) (neg2 b21) (neg2 b323) (neg2 b17) (neg2 b293) (neg2 b20) (neg2 b85) (neg2 b378) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b101 : ¬ v 101 := u6x4 (d10264 v h) b28 (neg2 b293) b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15619 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : v 10 := u5x0 (d15480 v h) b33 b18 b69 b476
  have b508 : ¬ v 508 := u5x0 (d15545 v h) b33 b18 b69 b476
  have b60 : v 60 := u5x0 (d15604 v h) b33 b18 b69 b476
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b477 : v 477 := u19x0 (d15611 v h) (neg2 b173) b177 (neg2 b85) (neg2 b68) b548 b576 b444 b342 b324 (neg2 b75) (neg2 b73) (neg2 b57) b508 (neg2 b10) b33 b59 b18 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : v 509 := u17x0 (d15615 v h) b414 (neg2 b477) (neg2 b173) (neg2 b85) b81 (neg2 b58) b548 b576 b444 (neg2 b60) b508 (neg2 b10) b33 b241 b59 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b17 : v 17 := u7x0 (d15617 v h) (neg2 b323) (neg2 b477) (neg2 b93) b575 b576 b444
  have b20 : ¬ v 20 := u23x0 (d15618 v h) (neg2 b17) (neg2 b375) (neg2 b29) (neg2 b36) (neg2 b299) (neg2 b293) b207 (neg2 b93) b607 b579 b443 (neg2 b378) b575 (neg2 b381) (neg2 b85) b576 b444 (neg2 b60) b508 (neg2 b10) b33 b59
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b5 : v 5 := u13x0 (d15318 v h) (neg2 b29) (neg2 b36) (neg2 b335) (neg2 b477) (neg2 b93) b576 b508 (neg2 b58) b444 b33 b59 b476
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d15620 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 604 ∨ v 182 ∨ v 17 ∨ ¬ v 21 ∨ v 183 ∨ v 79 ∨ ¬ v 275 ∨ ¬ v 27 ∨ ¬ v 335 ∨ ¬ v 10 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  exact u5x5 (d10487 v h) (neg2 b275) b17 (neg2 b100) b604 b606

theorem d15621 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 21 ∨ v 62 ∨ v 183 ∨ v 79 ∨ v 493 ∨ ¬ v 44 ∨ ¬ v 275 ∨ ¬ v 27 ∨ v 422 ∨ v 434 ∨ ¬ v 20 ∨ v 554 ∨ v 582 ∨ ¬ v 335 ∨ ¬ v 413 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 380 ∨ ¬ v 508 ∨ v 60 ∨ ¬ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b22 : ¬ v 22 := u4x1 h.g4.c384 (neg2 b20) (neg2 b44) (neg2 b46)
  have b604 : ¬ v 604 := u3x0 h.g38.c3360 (neg2 b64) b22
  have b29 : ¬ v 29 := u12x0 (d15620 v h) b604 b182 b17 (neg2 b21) b183 b79 (neg2 b275) (neg2 b27) (neg2 b335) (neg2 b10) (neg2 b72)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b6 : ¬ v 6 := u11x3 (d15500 v h) (neg2 b275) b552 b580 (neg2 b27) b554 b582 (neg2 b413) b475 (neg2 b508) b476
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b35 : ¬ v 35 := u4x0 h.g6.c520 (neg2 b38) (neg2 b43) (neg2 b46)
  exact u3x3 h.g29.c2555 (neg2 b508) (neg2 b61) b35

theorem d15624 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 335 ∨ v 445 ∨ ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b19 : v 19 := u3x2 h.g32.c2779 (neg2 b550) (neg2 b335)
  exact u7x7 (d15296 v h) (neg2 b353) (neg2 b19) b445 b477 (neg2 b58) b444 b476

theorem d15625 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 493 ∨ ¬ v 44 ∨ ¬ v 275 ∨ v 550 ∨ ¬ v 27 ∨ v 422 ∨ v 434 ∨ ¬ v 20 ∨ v 554 ∨ v 582 ∨ ¬ v 335 ∨ ¬ v 413 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 380 ∨ ¬ v 508 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u6x3 (d10147 v h) (neg2 b281) b18 (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b62 : v 62 := u25x2 (d15621 v h) (neg2 b64) (neg2 b21) b183 b79 b493 (neg2 b44) (neg2 b275) (neg2 b27) b422 b434 (neg2 b20) b554 b582 (neg2 b335) (neg2 b413) (neg2 b10) (neg2 b379) b475 (neg2 b377) (neg2 b380) (neg2 b508) b60 (neg2 b33) b476
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15626 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 275 ∨ ¬ v 413 ∨ ¬ v 10 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b93 : v 93 := u23x0 (d15625 v h) b493 (neg2 b44) (neg2 b275) b550 (neg2 b27) b422 b434 (neg2 b20) b554 b582 (neg2 b335) (neg2 b413) (neg2 b10) (neg2 b379) b475 (neg2 b377) (neg2 b380) (neg2 b508) b60 (neg2 b33) b18 b476
  have b576 : v 576 := u9x3 (d15428 v h) (neg2 b281) (neg2 b27) (neg2 b93) b477 (neg2 b58) b444 b18 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  have b311 : ¬ v 311 := u3x1 h.g24.c2188 (neg2 b413) b14
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  have b604 : ¬ v 604 := u3x0 h.g38.c3361 (neg2 b65) b23
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b29 : ¬ v 29 := u12x0 (d15620 v h) b604 b182 b17 (neg2 b21) b183 b79 (neg2 b275) (neg2 b27) (neg2 b335) (neg2 b10) (neg2 b72)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d15627 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 335 ∨ ¬ v 281 ∨ ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 444 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b6 : v 6 := u9x1 (d15494 v h) b21 (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) b18 b476
  have b19 : v 19 := u8x0 (d15295 v h) b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d15628 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b413 : v 413 := u10x0 (d15491 v h) b477 b444 b60 (neg2 b68) (neg2 b508) (neg2 b10) b59 b18 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b8 : ¬ v 8 := u11x0 (d15627 v h) (neg2 b20) (neg2 b335) (neg2 b281) (neg2 b10) (neg2 b68) (neg2 b63) b444 b477 b18 b476
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b275 : ¬ v 275 := u12x1 (d15626 v h) b8 (neg2 b413) (neg2 b10) (neg2 b58) (neg2 b508) b444 b477 b60 (neg2 b33) b18 b476
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : ¬ v 3 := u10x1 (d15493 v h) (neg2 b323) (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) (neg2 b10) b18 b476
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  exact u2x2 h.g25.c2204 (neg2 b417) b41

theorem d15629 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 63 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u9x2 (d15428 v h) (neg2 b281) (neg2 b27) b576 b477 (neg2 b58) b444 b18 b476
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d15630 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 548 ∨ ¬ v 20 ∨ ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b10 : ¬ v 10 := u10x0 (d15628 v h) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b425 : ¬ v 425 := u10x0 (d15629 v h) (neg2 b20) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b6 : v 6 := u13x0 (d15424 v h) (neg2 b3) (neg2 b374) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b10 b59 b18 b476
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b54 : ¬ v 54 := u4x3 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b49)
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b45) (neg2 b46)
  have b5 : ¬ v 5 := u15x8 (d15294 v h) (neg2 b8) (neg2 b3) (neg2 b275) (neg2 b45) (neg2 b281) (neg2 b335) (neg2 b20) b394 (neg2 b63) (neg2 b68) (neg2 b6) b444 b59 b18
  have b465 : v 465 := u5x4 (d9940 v h) b61 (neg2 b380) b22 b466
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  exact u2x2 h.g27.c2372 (neg2 b465) b287

theorem d15631 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 8 ∨ ¬ v 275 ∨ v 544 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b4 : ¬ v 4 := u12x9 (d15421 v h) b3 (neg2 b275) b60 b544 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b18 b476
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b137 : ¬ v 137 := u10x0 (d15286 v h) (neg2 b275) b546 (neg2 b8) (neg2 b414) (neg2 b445) b544 (neg2 b508) (neg2 b75) b476
  exact u4x4 (d10470 v h) (neg2 b73) b18 b137 b136

theorem d15632 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b10 : ¬ v 10 := u10x0 (d15628 v h) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b425 : ¬ v 425 := u10x0 (d15629 v h) (neg2 b20) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b3 : v 3 := u11x0 (d15631 v h) (neg2 b8) (neg2 b275) b544 (neg2 b68) (neg2 b508) b444 b477 b60 b18 b476
  have b6 : v 6 := u13x0 (d15424 v h) (neg2 b3) (neg2 b374) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b10 b59 b18 b476
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b548 : ¬ v 548 := u13x1 (d15630 v h) (neg2 b3) (neg2 b20) (neg2 b374) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b576 : v 576 := u7x4 (d15522 v h) b17 b550 b578 (neg2 b275) b548 (neg2 b68)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b5 : ¬ v 5 := u15x8 (d15294 v h) (neg2 b8) (neg2 b3) (neg2 b275) (neg2 b45) (neg2 b281) (neg2 b335) (neg2 b20) b394 (neg2 b63) (neg2 b68) (neg2 b6) b444 b59 b18
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b29 : v 29 := u15x7 (d15262 v h) (neg2 b8) b554 b582 (neg2 b7) (neg2 b341) (neg2 b413) (neg2 b374) (neg2 b2) (neg2 b508) b206 b579 b551 b475 b476
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d15633 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b10 : ¬ v 10 := u10x0 (d15628 v h) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b20 : ¬ v 20 := u11x0 (d15632 v h) (neg2 b374) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b3 : v 3 := u11x0 (d15631 v h) (neg2 b8) (neg2 b275) b544 (neg2 b68) (neg2 b508) b444 b477 b60 b18 b476
  have b137 : ¬ v 137 := u4x0 h.g41.c3724 (neg2 b172) (neg2 b414) (neg2 b445)
  have b2 : ¬ v 2 := u8x4 (d15271 v h) (neg2 b414) b477 (neg2 b5) (neg2 b3) b475 b10 b476
  exact u4x4 (d15548 v h) b2 b137 (neg2 b58) b138

theorem d15634 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 275 ∨ ¬ v 323 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  exact u4x4 (d10440 v h) b17 (neg2 b323) b445 b444

theorem d15635 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 63 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : ¬ v 425 := u10x0 (d15629 v h) (neg2 b20) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u5x5 (d9908 v h) b60 (neg2 b378) b8 b426 b425

theorem d15636 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 375 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b17 : v 17 := u4x0 (d15634 v h) (neg2 b275) (neg2 b323) b444
  have b20 : ¬ v 20 := u11x0 (d15635 v h) (neg2 b17) (neg2 b3) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d15637 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 375 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b425 : ¬ v 425 := u10x0 (d15629 v h) (neg2 b20) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b17 : ¬ v 17 := u11x1 (d15635 v h) (neg2 b20) (neg2 b3) b10 (neg2 b58) (neg2 b63) b444 b477 b60 b18 b476
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15638 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 4 ∨ ¬ v 323 ∨ v 544 ∨ ¬ v 68 ∨ ¬ v 73 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d15639 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b10 : ¬ v 10 := u10x0 (d15628 v h) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b374 : ¬ v 374 := u10x0 (d15633 v h) (neg2 b68) (neg2 b508) b444 b477 b60 (neg2 b33) b59 b18 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b4 : ¬ v 4 := u11x7 (d15418 v h) (neg2 b375) b60 (neg2 b68) (neg2 b508) b477 (neg2 b58) b444 b10 b18 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b275 : ¬ v 275 := u11x0 (d15636 v h) (neg2 b375) b10 (neg2 b58) (neg2 b508) b444 b477 b60 (neg2 b33) b18 b476
  have b3 : v 3 := u8x0 (d15638 v h) b4 (neg2 b323) b544 (neg2 b68) (neg2 b73) b60 b18
  have b20 : ¬ v 20 := u12x1 (d15637 v h) (neg2 b3) (neg2 b375) b10 (neg2 b58) (neg2 b508) b444 b477 b60 (neg2 b33) b18 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b606 : ¬ v 606 := u3x0 h.g38.c3374 (neg2 b341) b20
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : ¬ v 6 := u11x1 (d15488 v h) (neg2 b375) (neg2 b445) b413 b477 b60 (neg2 b58) (neg2 b508) b59 b18 b476
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b29 : v 29 := u29x12 (d15251 v h) b275 b554 b582 (neg2 b8) (neg2 b7) (neg2 b53) (neg2 b51) b437 b550 b578 b606 (neg2 b445) b5 b79 b60 (neg2 b508) (neg2 b75) b603 b579 b551 b547 b475 b575 (neg2 b380) (neg2 b381) b6 b59 b476
  exact u17x17 (d15269 v h) b477 (neg2 b86) b243 (neg2 b94) (neg2 b29) b5 (neg2 b78) b60 (neg2 b63) b242 b241 (neg2 b58) b6 b444 b10 b18 b476

theorem d15640 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 17 ∨ v 4 ∨ ¬ v 34 ∨ ¬ v 281 ∨ v 546 ∨ v 449 ∨ v 543 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b454 : v 454 := u7x2 (d10936 v h) b18 b4 b546 (neg2 b281) b543 b61
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d15641 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 61 ∨ ¬ v 63 ∨ v 422 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 377 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15642 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 63 ∨ v 4 ∨ v 37 ∨ ¬ v 509 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 546 ∨ ¬ v 20 ∨ ¬ v 275 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b61 : v 61 := u10x0 (d15640 v h) b17 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18
  have b548 : ¬ v 548 := u9x0 (d15641 v h) (neg2 b61) (neg2 b63) b422 (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b377) b60
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u6x3 (d10353 v h) b445 b443 b444 (neg2 b509) (neg2 b173)
  have b576 : v 576 := u9x3 (d15428 v h) (neg2 b281) (neg2 b27) (neg2 b93) b477 (neg2 b58) b444 b18 b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b353 : ¬ v 353 := u7x0 (d15296 v h) (neg2 b19) b445 b477 (neg2 b58) b444 b476
  have b29 : ¬ v 29 := u4x3 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  exact u4x4 (d10167 v h) b353 (neg2 b89) b559 b560

theorem d15643 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 4 ∨ v 37 ∨ ¬ v 509 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 546 ∨ ¬ v 20 ∨ ¬ v 275 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b17 : v 17 := u18x0 (d15642 v h) (neg2 b63) b4 b37 (neg2 b509) (neg2 b281) (neg2 b44) b546 (neg2 b20) (neg2 b275) (neg2 b10) (neg2 b58) b444 b477 b60 (neg2 b33) b18 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  exact u7x7 (d15375 v h) b37 (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583

theorem d15644 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 63 ∨ ¬ v 34 ∨ v 522 ∨ v 390 ∨ ¬ v 2 ∨ ¬ v 377 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d15645 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 19 ∨ ¬ v 335 ∨ ¬ v 281 ∨ ¬ v 68 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u8x8 (d15295 v h) b19 b548 b576 (neg2 b281) (neg2 b335) (neg2 b68) b444 b18

theorem d15646 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b509 : v 509 := u11x1 (d15546 v h) b445 b444 b477 (neg2 b58) b60 b508 (neg2 b10) b507 b18 b476
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b63 : ¬ v 63 := u17x0 (d15643 v h) b4 b37 (neg2 b509) (neg2 b281) (neg2 b44) b546 (neg2 b20) (neg2 b275) (neg2 b10) (neg2 b58) b444 b477 b60 (neg2 b33) b18 b476
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b61 : ¬ v 61 := u7x0 (d15645 v h) b19 (neg2 b335) (neg2 b281) (neg2 b68) b444 b18
  have b454 : v 454 := u7x2 (d10936 v h) b18 b4 b546 (neg2 b281) b543 b61
  have b17 : v 17 := u10x1 (d15640 v h) b61 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  exact u2x2 h.g27.c2366 (neg2 b462) b53

theorem d15647 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b8 : v 8 := u14x0 (d15646 v h) (neg2 b20) (neg2 b374) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b63 : ¬ v 63 := u11x6 (d15627 v h) (neg2 b8) (neg2 b20) (neg2 b335) (neg2 b281) (neg2 b10) (neg2 b68) b444 b477 b18 b476
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b43) (neg2 b44)
  have b61 : ¬ v 61 := u7x0 (d15645 v h) b19 (neg2 b335) (neg2 b281) (neg2 b68) b444 b18
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  exact u10x10 (d15640 v h) b61 b17 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18

theorem d15648 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b8 : v 8 := u14x0 (d15646 v h) (neg2 b20) (neg2 b374) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b3 : ¬ v 3 := u14x0 (d15647 v h) (neg2 b20) (neg2 b374) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d15649 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 445 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 507 ∨ v 508 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d15650 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b20 : ¬ v 20 := u13x0 (d15648 v h) (neg2 b374) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b3 : ¬ v 3 := u9x0 (d15649 v h) (neg2 b8) (neg2 b17) (neg2 b445) (neg2 b10) (neg2 b341) b507 b508 (neg2 b33)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b172 : ¬ v 172 := u4x1 h.g41.c3724 (neg2 b137) (neg2 b414) (neg2 b445)
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g2.c233 (neg2 b8) (neg2 b34) (neg2 b36)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b2 : ¬ v 2 := u11x0 (d15549 v h) (neg2 b34) (neg2 b26) (neg2 b8) (neg2 b29) b398 (neg2 b36) b394 (neg2 b58) (neg2 b10) b59
  have b104 : ¬ v 104 := u5x1 (d10315 v h) b52 b208 b207 b206
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d15652 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 20 ∨ ¬ v 375 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b63 : v 63 := u5x0 (d9980 v h) (neg2 b377) b35 b522 b521
  exact u10x10 (d15493 v h) (neg2 b323) (neg2 b3) (neg2 b281) b477 b444 (neg2 b68) (neg2 b63) (neg2 b10) b18 b476

theorem d15653 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 375 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b425 : ¬ v 425 := u12x0 (d15652 v h) (neg2 b20) (neg2 b375) (neg2 b68) (neg2 b10) (neg2 b58) b444 b477 b60 (neg2 b33) b18 b476
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15654 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b374 : ¬ v 374 := u12x0 (d15650 v h) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b20 : ¬ v 20 := u12x0 (d15653 v h) (neg2 b375) (neg2 b68) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b18 b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b17 : ¬ v 17 := u9x2 (d15649 v h) (neg2 b3) (neg2 b8) (neg2 b445) (neg2 b10) (neg2 b341) b507 b508 (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b21 : v 21 := u9x7 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b29
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d15655 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 576 ∨ v 548 ∨ v 544 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b509 : v 509 := u11x1 (d15546 v h) b445 b444 b477 (neg2 b58) b60 b508 (neg2 b10) b507 b18 b476
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b93 : ¬ v 93 := u9x2 (d15428 v h) (neg2 b281) (neg2 b27) b576 b477 (neg2 b58) b444 b18 b476
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b85 : ¬ v 85 := u10x1 (d15565 v h) b544 (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b73 : v 73 := u3x0 (d10327 v h) b172 b173
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  exact u4x4 (d10470 v h) (neg2 b73) b18 b137 b136

theorem d15656 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 21 ∨ v 576 ∨ v 548 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b509 : v 509 := u11x1 (d15546 v h) b445 b444 b477 (neg2 b58) b60 b508 (neg2 b10) b507 b18 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b550 : ¬ v 550 := u7x0 (d15624 v h) (neg2 b335) b445 (neg2 b58) b444 b477 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b93 : ¬ v 93 := u9x2 (d15428 v h) (neg2 b281) (neg2 b27) b576 b477 (neg2 b58) b444 b18 b476
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b137 : ¬ v 137 := u3x0 (d10325 v h) b172 b173
  have b73 : v 73 := u3x0 (d10327 v h) b172 b173
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  exact u4x4 (d10470 v h) (neg2 b73) b18 b137 b136

theorem d15657 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ v 576 ∨ v 548 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b445 : v 445 := u12x0 (d15656 v h) b21 b576 b548 (neg2 b10) (neg2 b58) b508 b444 b477 b60 b18 b476
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b2 : ¬ v 2 := u11x0 (d15549 v h) (neg2 b34) (neg2 b26) (neg2 b8) (neg2 b29) b398 (neg2 b36) b394 (neg2 b58) (neg2 b10) b59
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  exact u2x2 h.g23.c2076 (neg2 b385) b275

theorem d15658 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 26 ∨ v 20 ∨ ¬ v 8 ∨ v 68 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b42) (neg2 b44)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b602 : ¬ v 602 := u3x0 h.g37.c3331 (neg2 b329) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b3 : ¬ v 3 := u9x0 (d15649 v h) (neg2 b8) (neg2 b17) (neg2 b445) (neg2 b10) (neg2 b341) b507 b508 (neg2 b33)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b92 : ¬ v 92 := u5x4 (d10481 v h) b3 (neg2 b275) b574 b572
  have b99 : ¬ v 99 := u5x4 (d10486 v h) b3 (neg2 b275) b602 b600
  have b85 : ¬ v 85 := u5x4 (d10476 v h) b3 (neg2 b275) b546 b544
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b2 : v 2 := u6x4 (d9811 v h) (neg2 b58) b72 b144 b143 b142
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  exact u4x4 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d15659 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b508 : ¬ v 508 := u7x0 (d15639 v h) b444 b477 b60 b18 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : ¬ v 68 := u11x0 (d15654 v h) (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b8 : v 8 := u12x0 (d15655 v h) b576 b548 b544 (neg2 b10) (neg2 b58) b508 b444 b477 b60 b18 b476
  have b20 : ¬ v 20 := u14x0 (d15657 v h) (neg2 b8) b576 b548 (neg2 b10) (neg2 b58) b508 b444 b477 b60 (neg2 b33) b59 b18 b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b275 : ¬ v 275 := u14x0 (d15658 v h) (neg2 b26) b20 (neg2 b8) b68 (neg2 b10) (neg2 b341) (neg2 b58) b508 b444 b60 b18 b69 b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d15660 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 10 ∨ ¬ v 341 ∨ v 507 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 378 ∨ v 508 ∨ v 444 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d15661 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 10 ∨ ¬ v 58 ∨ v 508 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b6 : ¬ v 6 := u12x9 (d15307 v h) (neg2 b341) b509 (neg2 b45) b426 b445 b60 b508 b443 (neg2 b378) b444 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : ¬ v 29 := u8x1 (d15215 v h) (neg2 b27) b60 (neg2 b58) b6 b444 b10 b18
  exact u5x5 (d10362 v h) (neg2 b347) b29 b477 b476 b475

theorem d15662 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 53 ∨ v 417 ∨ ¬ v 8 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d15663 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 53 ∨ v 413 ∨ ¬ v 287 ∨ ¬ v 58 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b61 : v 61 := u11x0 (d15481 v h) (neg2 b3) (neg2 b2) (neg2 b7) (neg2 b323) b450 (neg2 b414) b477 (neg2 b58) b18 b476
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d15664 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u7x0 (d15639 v h) b444 b477 b60 b18 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b10 : ¬ v 10 := u8x0 (d15659 v h) (neg2 b58) b444 b477 b60 b18 b69 b476
  have b8 : v 8 := u11x0 (d15660 v h) b10 (neg2 b341) b507 (neg2 b379) b411 (neg2 b378) b508 b444 b60 b18
  have b445 : v 445 := u9x0 (d15661 v h) b10 (neg2 b58) b508 b444 b477 b60 b18 b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b275 : v 275 := u13x0 (d15663 v h) (neg2 b21) (neg2 b35) (neg2 b53) b413 (neg2 b287) (neg2 b58) b477 b60 (neg2 b33) b59 b18 b476
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b20 : ¬ v 20 := u7x1 (d15662 v h) (neg2 b17) (neg2 b21) (neg2 b53) b417 (neg2 b8) b60
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b28 : ¬ v 28 := u4x1 h.g5.c457 (neg2 b26) (neg2 b42) (neg2 b44)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b172 : v 172 := u4x0 (d10335 v h) b173 (neg2 b414) (neg2 b445)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b68 : v 68 := u4x1 (d10404 v h) (neg2 b66) b69 b70
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  exact u2x2 h.g20.c1811 (neg2 b343) b83

theorem d15665 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 3 ∨ v 449 ∨ v 546 ∨ ¬ v 20 ∨ ¬ v 281 ∨ v 543 ∨ ¬ v 378 ∨ v 61 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u3x2 h.g29.c2547 (neg2 b507) (neg2 b378)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u10x10 (d15640 v h) b61 b17 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18

theorem d15666 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 27 ∨ v 481 ∨ ¬ v 281 ∨ v 8 ∨ ¬ v 335 ∨ ¬ v 10 ∨ v 68 ∨ v 508 ∨ v 444 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b49 : ¬ v 49 := u4x2 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b85 : ¬ v 85 := u7x6 (d12894 v h) b8 (neg2 b281) (neg2 b341) (neg2 b378) b544 b4
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b17 : v 17 := u10x1 (d15640 v h) b61 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b336 : ¬ v 336 := u2x0 h.g20.c1751 b77
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b337 : v 337 := u6x2 (d10077 v h) b90 b340 (neg2 b335) b339 b336
  have b73 : v 73 := u11x1 (d15173 v h) b19 b21 b547 b443 b575 b508 b576 b548 b444 b507
  have b78 : ¬ v 78 := u3x1 h.g20.c1769 (neg2 b337) b6
  exact u6x6 (d9812 v h) b78 (neg2 b73) b149 b147 b148 b18

theorem d15667 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 8 ∨ v 445 ∨ ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b27 : v 27 := u5x3 (d9956 v h) b62 (neg2 b377) b490 b489
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b508 : ¬ v 508 := u7x0 (d15639 v h) b444 b477 b60 b18 b69 b476
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b507 : ¬ v 507 := u12x0 (d15665 v h) (neg2 b3) b449 b546 (neg2 b20) (neg2 b281) b543 (neg2 b378) b61 (neg2 b376) (neg2 b33) b18
  have b34 : ¬ v 34 := u18x0 (d15666 v h) b507 (neg2 b3) (neg2 b275) (neg2 b341) (neg2 b27) b481 (neg2 b281) b8 (neg2 b335) (neg2 b10) b68 b508 b444 (neg2 b376) (neg2 b33) b18 b69
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b475 : v 475 := u12x5 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 (neg2 b377) b60 b508 (neg2 b10) b507 b476
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d15668 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 20 ∨ v 8 ∨ v 445 ∨ ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b275 : ¬ v 275 := u12x0 (d15667 v h) (neg2 b341) (neg2 b20) b8 b445 (neg2 b10) b444 b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b93 : ¬ v 93 := u8x7 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u3x0 (d10330 v h) b172 b173
  have b137 : ¬ v 137 := u3x0 (d10325 v h) b172 b173
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  exact u5x5 (d10395 v h) (neg2 b413) (neg2 b375) b137 b136 b138

end Cached8101.AsymSevenEight
