import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup35

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16485 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b62 : v 62 := u9x2 (d16471 v h) b19 b61 b444 b17 (neg2 b20) b70 b69 b476
  have b552 : ¬ v 552 := u5x0 (d16483 v h) (neg2 b62) (neg2 b20) (neg2 b60) (neg2 b18)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b63 : ¬ v 63 := u8x3 (d16095 v h) b21 (neg2 b275) b444 b17 b477 (neg2 b68) b476
  have b554 : ¬ v 554 := u6x0 (d15261 v h) b477 b445 (neg2 b58) b444 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b29 : ¬ v 29 := u16x0 (d16484 v h) (neg2 b53) (neg2 b9) (neg2 b509) b554 (neg2 b49) b390 b386 b445 (neg2 b275) b552 b444 (neg2 b58) b59 (neg2 b60) b476
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b93 : ¬ v 93 := u11x2 (d16469 v h) (neg2 b275) b207 b19 b61 b444 b21 b17 b70 b69 b476
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  exact u13x13 (d16462 v h) (neg2 b275) b29 (neg2 b6) (neg2 b86) (neg2 b137) b19 b61 b444 b17 (neg2 b20) b70 b69 b476

theorem d16486 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b62 : v 62 := u9x2 (d16471 v h) b19 b61 b444 b17 (neg2 b20) b70 b69 b476
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b477 : v 477 := u8x0 (d16485 v h) (neg2 b275) b444 b17 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b36 : v 36 := u5x2 (d9985 v h) (neg2 b62) (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  exact u2x2 h.g27.c2366 (neg2 b462) b53

theorem d16487 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 525 ∨ v 509 ∨ ¬ v 41 ∨ ¬ v 323 ∨ ¬ v 62 ∨ v 61 ∨ v 21 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b36 : v 36 := u5x2 (d9985 v h) (neg2 b62) (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : ¬ v 45 := u4x3 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d16488 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 525 ∨ v 517 ∨ ¬ v 62 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inl z))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b34 : v 34 := u5x2 (d9977 v h) (neg2 b60) (neg2 b376) b517 b518
  have b36 : v 36 := u5x2 (d9985 v h) (neg2 b62) (neg2 b378) b526 b525
  exact u4x4 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d16489 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 27 ∨ ¬ v 293 ∨ ¬ v 375 ∨ v 393 ∨ v 389 ∨ v 385 ∨ ¬ v 62 ∨ v 444 ∨ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b347 : v 347 := u9x0 (d16488 v h) b525 b517 (neg2 b62) (neg2 b20) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b63 : ¬ v 63 := u12x0 (d16453 v h) (neg2 b86) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b36 : v 36 := u23x0 (d16463 v h) (neg2 b27) (neg2 b293) (neg2 b64) (neg2 b41) b414 b299 (neg2 b375) b393 b389 b385 b63 (neg2 b6) (neg2 b85) (neg2 b20) b507 (neg2 b376) b411 (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : ¬ v 102 := u11x6 (d16470 v h) (neg2 b36) b614 b537 b517 b63 (neg2 b445) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b35 : v 35 := u6x0 (d10217 v h) (neg2 b287) b586 (neg2 b95) b584 b583
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d16490 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b19 : ¬ v 19 := u10x0 (d16480 v h) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b62 : v 62 := u9x2 (d16471 v h) b19 b61 b444 b17 (neg2 b20) b70 b69 b476
  have b275 : ¬ v 275 := u7x0 (d16486 v h) b444 b17 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b477 : v 477 := u12x0 (d16487 v h) b525 b509 (neg2 b41) (neg2 b323) (neg2 b62) b61 b21 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b347 : v 347 := u9x0 (d16488 v h) b525 b517 (neg2 b62) (neg2 b20) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b173 : v 173 := u17x0 (d16489 v h) (neg2 b27) (neg2 b293) (neg2 b375) b393 b389 b385 (neg2 b62) b444 b21 b17 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b37 : ¬ v 37 := u4x1 h.g6.c508 (neg2 b33) (neg2 b41) (neg2 b45)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b36 : v 36 := u7x2 (d16193 v h) (neg2 b62) b586 b614 b241 (neg2 b293) b583
  exact u11x11 (d16470 v h) (neg2 b36) b614 b537 b517 b63 (neg2 b445) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)

theorem d16491 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 29 ∨ ¬ v 7 ∨ ¬ v 42 ∨ ¬ v 9 ∨ v 477 ∨ ¬ v 374 ∨ ¬ v 275 ∨ v 19 ∨ ¬ v 444 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b22 : ¬ v 22 := u4x1 h.g4.c375 (neg2 b18) (neg2 b42) (neg2 b46)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b606 : ¬ v 606 := u3x0 h.g38.c3376 (neg2 b353) b22
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b93 : ¬ v 93 := u5x4 (d10482 v h) (neg2 b275) b17 b576 b578
  have b100 : ¬ v 100 := u5x2 (d10487 v h) (neg2 b275) b17 b604 b606
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : v 8 := u3x2 h.g31.c2739 (neg2 b546) (neg2 b341)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16492 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 347 ∨ v 477 ∨ ¬ v 275 ∨ v 19 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b2 : ¬ v 2 := u12x0 (d16111 v h) b323 (neg2 b444) (neg2 b20) b508 (neg2 b33) b17 (neg2 b341) (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b173 : v 173 := u14x0 (d16491 v h) (neg2 b29) (neg2 b7) (neg2 b42) (neg2 b9) b477 (neg2 b374) (neg2 b275) b19 (neg2 b444) b17 b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d16493 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 6 ∨ ¬ v 137 ∨ ¬ v 36 ∨ ¬ v 42 ∨ v 522 ∨ v 63 ∨ ¬ v 377 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  exact u9x9 (d16460 v h) (neg2 b207) (neg2 b42) (neg2 b36) (neg2 b27) b522 b63 (neg2 b6) (neg2 b137) (neg2 b377)

theorem d16494 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 29 ∨ v 612 ∨ v 37 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 509 ∨ v 522 ∨ v 477 ∨ ¬ v 275 ∨ v 548 ∨ v 63 ∨ v 17 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b30 : v 30 := u5x0 (d10365 v h) (neg2 b353) b477 b476 b475
  have b207 : ¬ v 207 := u9x0 (d16493 v h) (neg2 b6) (neg2 b137) (neg2 b36) (neg2 b42) b522 b63 (neg2 b377) (neg2 b74)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  exact u3x3 h.g35.c3100 (neg2 b580) (neg2 b60) b26

theorem d16495 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 477 ∨ ¬ v 275 ∨ v 19 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b2 : ¬ v 2 := u12x0 (d16111 v h) b323 (neg2 b444) (neg2 b20) b508 (neg2 b33) b17 (neg2 b341) (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b29 : ¬ v 29 := u10x0 (d16492 v h) b347 b477 (neg2 b275) b19 b17 (neg2 b20) b70 b69 b476
  have b173 : v 173 := u16x0 (d16494 v h) b29 b612 b37 (neg2 b36) (neg2 b42) (neg2 b509) b522 b477 (neg2 b275) b548 b63 b17 (neg2 b68) b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d16496 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 275 ∨ v 19 ∨ ¬ v 61 ∨ v 21 ∨ v 17 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u7x7 (d16279 v h) b19 b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)

theorem d16498 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 608 ∨ ¬ v 353 ∨ v 207 ∨ v 612 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 477 ∨ ¬ v 509 ∨ v 607 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b610 : v 610 := u6x2 (d10264 v h) b28 (neg2 b293) b608 (neg2 b101) b607
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d16499 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 353 ∨ v 207 ∨ ¬ v 42 ∨ v 612 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 477 ∨ ¬ v 509 ∨ v 530 ∨ v 390 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b26 : ¬ v 26 := u4x0 h.g5.c456 (neg2 b27) (neg2 b42) (neg2 b43)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b208 : v 208 := u11x0 (d16498 v h) b608 (neg2 b353) b207 b612 (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b607 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b30 : v 30 := u3x2 h.g35.c3120 (neg2 b582) (neg2 b353)
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  exact u2x2 h.g30.c2626 (neg2 b529) b46

theorem d16500 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 42 ∨ ¬ v 36 ∨ v 534 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 381 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b47 : ¬ v 47 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42)
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  exact u2x2 h.g30.c2637 (neg2 b533) b47

theorem d16501 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 580 ∨ v 23 ∨ ¬ v 42 ∨ v 612 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 477 ∨ ¬ v 509 ∨ v 522 ∨ v 530 ∨ v 390 ∨ ¬ v 275 ∨ v 548 ∨ v 63 ∨ ¬ v 61 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b207 : ¬ v 207 := u9x0 (d16493 v h) (neg2 b6) (neg2 b137) (neg2 b36) (neg2 b42) b522 b63 (neg2 b377) (neg2 b74)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b359 : ¬ v 359 := u3x1 h.g32.c2782 (neg2 b550) b23
  have b27 : ¬ v 27 := u16x0 (d16499 v h) (neg2 b353) b207 (neg2 b42) b612 (neg2 b9) (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b530 b390 b63 (neg2 b61) (neg2 b58) (neg2 b60)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b208 : v 208 := u11x0 (d16498 v h) b608 (neg2 b353) b207 b612 (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b607 (neg2 b75)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16502 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 19 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b534 : ¬ v 534 := u8x0 (d15713 v h) (neg2 b374) b19 b21 b17 (neg2 b444) b70 b69
  have b347 : ¬ v 347 := u7x0 (d16496 v h) (neg2 b275) b19 (neg2 b61) b21 b17 (neg2 b68)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b477 : v 477 := u9x1 (d16495 v h) b347 (neg2 b275) b19 b17 (neg2 b20) b70 b69 b476
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b23 : ¬ v 23 := u8x0 (d16500 v h) (neg2 b42) (neg2 b36) b534 b63 (neg2 b20) (neg2 b381) (neg2 b18)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b173 : v 173 := u19x0 (d16501 v h) b580 b23 (neg2 b42) b612 (neg2 b9) (neg2 b33) (neg2 b477) (neg2 b509) b522 b530 b390 (neg2 b275) b548 b63 (neg2 b61) b17 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b48 : ¬ v 48 := u4x3 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  exact u2x2 h.g30.c2648 (neg2 b537) b48

theorem d16503 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 578 ∨ v 550 ∨ v 576 ∨ v 548 ∨ v 21 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b93 : ¬ v 93 := u6x5 (d10206 v h) b21 (neg2 b299) b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d16504 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 173 ∨ ¬ v 7 ∨ v 275 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  exact u14x14 (d16464 v h) (neg2 b207) (neg2 b7) (neg2 b27) b393 b389 b385 b173 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)

theorem d16505 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 608 ∨ v 207 ∨ ¬ v 305 ∨ v 612 ∨ v 610 ∨ v 614 ∨ ¬ v 25 ∨ ¬ v 33 ∨ v 607 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b30 : v 30 := u6x0 (d10267 v h) (neg2 b305) b610 b608 (neg2 b101) b607
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u5x5 (d10272 v h) b38 (neg2 b305) b614 b612 (neg2 b102)

theorem d16506 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 207 ∨ ¬ v 305 ∨ ¬ v 50 ∨ v 612 ∨ v 582 ∨ v 610 ∨ ¬ v 29 ∨ v 614 ∨ ¬ v 25 ∨ ¬ v 9 ∨ ¬ v 33 ∨ v 529 ∨ v 389 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b26 : ¬ v 26 := u4x0 h.g5.c484 (neg2 b27) (neg2 b50) (neg2 b51)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b208 : v 208 := u11x0 (d16505 v h) b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b51)
  have b530 : v 530 := u5x4 (d9988 v h) b63 (neg2 b380) b38 b529
  exact u2x2 h.g30.c2629 (neg2 b530) b54

theorem d16507 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 50 ∨ ¬ v 36 ∨ v 533 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 381 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b55 : ¬ v 55 := u4x3 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b50)
  have b534 : v 534 := u5x3 (d9992 v h) b63 (neg2 b381) b39 b533
  exact u2x2 h.g30.c2640 (neg2 b534) b55

theorem d16508 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 580 ∨ v 23 ∨ v 612 ∨ v 582 ∨ v 610 ∨ ¬ v 7 ∨ ¬ v 29 ∨ v 614 ∨ ¬ v 25 ∨ ¬ v 9 ∨ ¬ v 33 ∨ v 529 ∨ v 550 ∨ v 275 ∨ v 548 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b207 : ¬ v 207 := u11x0 (d16504 v h) b173 (neg2 b7) b275 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b27 : ¬ v 27 := u18x0 (d16506 v h) b207 (neg2 b305) (neg2 b50) b612 b582 b610 (neg2 b29) b614 (neg2 b25) (neg2 b9) (neg2 b33) b529 b389 b63 (neg2 b61) (neg2 b58) (neg2 b60)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u11x11 (d16505 v h) b208 b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)

theorem d16509 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 19 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b275 : ¬ v 275 := u7x0 (d16502 v h) b19 b17 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b23 : ¬ v 23 := u8x0 (d16507 v h) (neg2 b50) (neg2 b36) b533 b63 (neg2 b20) (neg2 b381) (neg2 b18)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b173 : v 173 := u24x0 (d16508 v h) b580 b23 b612 b582 b610 (neg2 b7) (neg2 b29) b614 (neg2 b25) (neg2 b9) (neg2 b33) b529 b550 b275 b548 b63 (neg2 b61) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b56 : ¬ v 56 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b50)
  have b538 : v 538 := u5x3 (d9996 v h) b63 (neg2 b382) b40 b537
  exact u2x2 h.g30.c2651 (neg2 b538) b56

theorem d16510 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 173 ∨ ¬ v 293 ∨ ¬ v 9 ∨ ¬ v 347 ∨ v 299 ∨ ¬ v 323 ∨ v 389 ∨ v 385 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 583 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b35 : v 35 := u8x1 (d15898 v h) b37 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b544 : ¬ v 544 := u5x0 (d10924 v h) (neg2 b34) (neg2 b60) (neg2 b35) (neg2 b61)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b8 : v 8 := u6x0 (d13319 v h) b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d16511 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 293 ∨ ¬ v 9 ∨ v 299 ∨ ¬ v 323 ∨ v 393 ∨ v 389 ∨ v 385 ∨ v 548 ∨ ¬ v 444 ∨ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b36 : v 36 := u18x0 (d16510 v h) b173 (neg2 b293) (neg2 b9) (neg2 b347) b299 (neg2 b323) b389 b385 b63 (neg2 b61) (neg2 b20) b583 (neg2 b376) (neg2 b377) (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b23 : ¬ v 23 := u8x0 (d16507 v h) (neg2 b50) (neg2 b36) b533 b63 (neg2 b20) (neg2 b381) (neg2 b18)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b328 : v 328 := u7x2 (d10065 v h) b17 (neg2 b86) b325 b324 b327 (neg2 b323)
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b620 : v 620 := u5x3 (d10288 v h) b52 (neg2 b293) (neg2 b104) b619
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g39.c3519 (neg2 b620)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  exact u7x7 (d10097 v h) b21 (neg2 b86) b352 (neg2 b347) b349 b351 b348

theorem d16512 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 62 ∨ ¬ v 173 ∨ ¬ v 293 ∨ ¬ v 9 ∨ ¬ v 33 ∨ v 299 ∨ v 385 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 583 ∨ v 507 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b35 : v 35 := u8x1 (d15898 v h) b37 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  exact u7x7 (d16192 v h) b62 b26 b25 (neg2 b34) (neg2 b33) b341 (neg2 b376)

theorem d16513 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 477 ∨ ¬ v 9 ∨ ¬ v 347 ∨ v 537 ∨ v 517 ∨ v 578 ∨ v 393 ∨ v 576 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 382 ∨ ¬ v 376 ∨ v 575 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b40 : ¬ v 40 := u4x3 h.g5.c448 (neg2 b31) (neg2 b32) (neg2 b39)
  have b56 : ¬ v 56 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b50)
  have b538 : v 538 := u5x3 (d9996 v h) b63 (neg2 b382) b40 b537
  exact u2x2 h.g30.c2651 (neg2 b538) b56

theorem d16514 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b275 : ¬ v 275 := u7x0 (d16502 v h) b19 b17 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b477 : v 477 := u7x0 (d16509 v h) b19 b17 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b173 : v 173 := u18x0 (d16511 v h) (neg2 b293) (neg2 b9) b299 (neg2 b323) b393 b389 b385 b548 (neg2 b444) b21 b17 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : ¬ v 36 := u20x0 (d16513 v h) (neg2 b102) (neg2 b93) (neg2 b477) (neg2 b9) (neg2 b347) b537 b517 b578 b393 b576 b63 (neg2 b20) (neg2 b382) (neg2 b376) b575 (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b62 : v 62 := u17x1 (d16512 v h) b36 (neg2 b173) (neg2 b293) (neg2 b9) (neg2 b33) b299 b385 b63 (neg2 b61) (neg2 b20) b583 b507 (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  exact u4x4 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34) (neg2 b37)

theorem d16515 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 173 ∨ ¬ v 33 ∨ v 526 ∨ ¬ v 25 ∨ ¬ v 19 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b36 : ¬ v 36 := u8x0 (d16446 v h) b347 (neg2 b19) (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b60) (neg2 b18)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u5x5 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522 b521

theorem d16516 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 614 ∨ v 586 ∨ v 37 ∨ ¬ v 173 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 341 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 58 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d16517 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 477 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : v 19 := u6x0 (d16514 v h) b17 (neg2 b20) b70 b69 b476
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b347 : v 347 := u13x0 (d16515 v h) (neg2 b173) (neg2 b33) b526 (neg2 b25) (neg2 b19) b63 (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b378) (neg2 b60) (neg2 b18)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b36 : v 36 := u12x0 (d16516 v h) b614 b586 b37 (neg2 b173) (neg2 b33) (neg2 b25) (neg2 b341) b508 (neg2 b61) (neg2 b58) b206
  have b299 : v 299 := u11x7 (d15759 v h) (neg2 b19) b578 b550 b63 (neg2 b275) b17 (neg2 b36) (neg2 b20) (neg2 b68) (neg2 b444)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d16518 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u6x0 (d16514 v h) b17 (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b275 : ¬ v 275 := u7x0 (d16517 v h) b477 b17 (neg2 b20) b70 b69 b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : ¬ v 7 := u10x0 (d16479 v h) b389 b385 (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d16519 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 25 ∨ ¬ v 173 ∨ ¬ v 33 ∨ ¬ v 19 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  exact u13x13 (d16515 v h) b347 (neg2 b173) (neg2 b33) b526 (neg2 b25) (neg2 b19) b63 (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b378) (neg2 b60) (neg2 b18)

theorem d16520 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 347 ∨ ¬ v 25 ∨ ¬ v 173 ∨ ¬ v 33 ∨ ¬ v 293 ∨ ¬ v 19 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b29 : v 29 := u9x8 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28
  have b37 : v 37 := u8x0 (d15898 v h) b35 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  exact u4x4 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d16521 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u6x0 (d16518 v h) b17 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : v 19 := u6x0 (d16514 v h) b17 (neg2 b20) b70 b69 b476
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b21 : ¬ v 21 := u6x0 (d16451 v h) b17 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b347 : v 347 := u12x0 (d16519 v h) (neg2 b25) (neg2 b173) (neg2 b33) (neg2 b19) b63 (neg2 b61) (neg2 b20) (neg2 b58) (neg2 b378) (neg2 b60) (neg2 b18)
  have b36 : v 36 := u13x0 (d16520 v h) (neg2 b347) (neg2 b25) (neg2 b173) (neg2 b33) (neg2 b293) (neg2 b19) b63 (neg2 b61) (neg2 b20) (neg2 b58) b69 b476
  have b299 : v 299 := u11x7 (d15759 v h) (neg2 b19) b578 b550 b63 (neg2 b275) b17 (neg2 b36) (neg2 b20) (neg2 b68) (neg2 b444)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d16522 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u6x0 (d16490 v h) b17 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u6x0 (d16514 v h) b17 (neg2 b20) b70 b69 b476
  have b477 : v 477 := u6x0 (d16518 v h) b17 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b275 : ¬ v 275 := u6x0 (d16521 v h) b17 (neg2 b20) b70 b69 b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b7 : ¬ v 7 := u10x0 (d16479 v h) b389 b385 (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16523 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 486 ∨ v 582 ∨ ¬ v 11 ∨ v 445 ∨ ¬ v 34 ∨ ¬ v 508 ∨ ¬ v 374 ∨ ¬ v 63 ∨ ¬ v 85 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 206 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b3 : v 3 := u5x0 (d10476 v h) (neg2 b275) b546 b544 (neg2 b85)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b29 : ¬ v 29 := u4x1 h.g5.c430 (neg2 b26) (neg2 b34) (neg2 b37)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d16524 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ ¬ v 374 ∨ v 21 ∨ v 386 ∨ ¬ v 63 ∨ v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b287 : ¬ v 287 := u6x1 (d10148 v h) b19 (neg2 b86) b548 b547 b550
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b582 : ¬ v 582 := u6x0 (d15260 v h) b477 b445 (neg2 b58) b444 b476
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b50 : ¬ v 50 := u4x2 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b53)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b2 : ¬ v 2 := u18x0 (d16523 v h) b486 b582 (neg2 b11) b445 (neg2 b34) (neg2 b508) (neg2 b374) (neg2 b63) (neg2 b85) (neg2 b341) (neg2 b275) b444 (neg2 b17) (neg2 b20) (neg2 b58) b206 (neg2 b18)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g6.c514 (neg2 b34) (neg2 b37) (neg2 b42)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b103 : ¬ v 103 := u5x2 (d10281 v h) b44 (neg2 b341) b615 b616
  have b96 : ¬ v 96 := u5x2 (d10226 v h) b44 (neg2 b341) b587 b588
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  exact u5x5 (d10042 v h) b96 b310 (neg2 b305) b307 b306

theorem d16525 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 287 ∨ ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 63 ∨ ¬ v 172 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 579 ∨ v 206 ∨ v 242 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b29 : ¬ v 29 := u4x1 h.g5.c430 (neg2 b26) (neg2 b34) (neg2 b37)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  exact u9x9 (d15482 v h) b27 (neg2 b172) b580 b582 b29 (neg2 b287) b579 b206 b242

theorem d16526 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 63 ∨ v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b21 : ¬ v 21 := u6x2 (d16256 v h) b323 (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b550 : v 550 := u16x0 (d16524 v h) (neg2 b374) b21 b386 (neg2 b63) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b335 : ¬ v 335 := u3x1 h.g32.c2779 (neg2 b550) b19
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b42 : ¬ v 42 := u4x2 h.g6.c514 (neg2 b34) (neg2 b37) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b26 : ¬ v 26 := u14x0 (d16525 v h) (neg2 b2) (neg2 b5) (neg2 b287) (neg2 b37) (neg2 b34) (neg2 b63) (neg2 b172) (neg2 b341) (neg2 b20) b579 b206 b242 (neg2 b18)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c542 (neg2 b34) (neg2 b37) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b97 : ¬ v 97 := u5x2 (d10236 v h) b51 (neg2 b287) b592 b591
  have b104 : ¬ v 104 := u5x2 (d10294 v h) b51 (neg2 b287) b620 b619
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b358 : v 358 := u5x4 (d10098 v h) b97 b354 b355 (neg2 b353)
  exact u2x2 h.g21.c1924 (neg2 b358) b104

theorem d16527 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 207 ∨ ¬ v 63 ∨ v 257 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 475 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b37 : v 37 := u6x2 (d15547 v h) (neg2 b63) b586 b614 (neg2 b275) b33
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b21 : ¬ v 21 := u4x1 h.g4.c346 (neg2 b18) (neg2 b34) (neg2 b37)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34) (neg2 b40)

theorem d16528 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 347 ∨ v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : v 323 := u12x0 (d16526 v h) (neg2 b63) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b508 : ¬ v 508 := u11x0 (d16527 v h) b207 (neg2 b63) b257 (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  have b29 : v 29 := u6x1 (d10214 v h) (neg2 b299) b582 b579 (neg2 b94) b580
  exact u4x4 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d16529 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b63 : ¬ v 63 := u12x0 (d16528 v h) b347 b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d16530 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b347 : v 347 := u11x0 (d16529 v h) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b323 : v 323 := u12x0 (d16526 v h) (neg2 b63) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  exact u10x10 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)

theorem d16531 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 63 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 507 ∨ v 443 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b36 : ¬ v 36 := u8x3 (d14870 v h) b63 b444 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16532 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 61 ∨ v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b347 : v 347 := u11x0 (d16529 v h) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b63 : ¬ v 63 := u11x0 (d16530 v h) b173 b61 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b21 : v 21 := u12x0 (d16531 v h) b63 (neg2 b341) (neg2 b275) b444 (neg2 b17) (neg2 b20) b507 b443 (neg2 b376) (neg2 b378) (neg2 b18)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  exact u4x4 (d16450 v h) b25 (neg2 b275) (neg2 b323) b476

theorem d16533 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 63 ∨ v 207 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 475 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b257 : v 257 := u11x3 (d16527 v h) (neg2 b508) b207 (neg2 b63) (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b558 : ¬ v 558 := u3x0 h.g33.c2862 (neg2 b341) b36
  have b556 : v 556 := u5x3 (d10479 v h) (neg2 b275) b33 b558 (neg2 b88)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b64 : v 64 := u2x1 h.g32.c2841 (neg2 b556)
  exact u3x3 h.g29.c2557 (neg2 b508) (neg2 b64) b38

theorem d16534 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 173 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b508 : ¬ v 508 := u10x0 (d16533 v h) (neg2 b63) b207 (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b21 : v 21 := u7x5 (d16378 v h) (neg2 b379) (neg2 b63) b19 (neg2 b93) b507 b508
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u8x8 (d15694 v h) b36 b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)

theorem d16535 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b63 : ¬ v 63 := u10x0 (d16534 v h) (neg2 b173) (neg2 b341) (neg2 b275) b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b21 : v 21 := u12x0 (d16531 v h) b63 (neg2 b341) (neg2 b275) b444 (neg2 b17) (neg2 b20) b507 b443 (neg2 b376) (neg2 b378) (neg2 b18)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16536 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 63 ∨ ¬ v 137 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 475 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b207 : v 207 := u10x2 (d16533 v h) (neg2 b508) (neg2 b63) (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d16537 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b508 : ¬ v 508 := u11x0 (d16536 v h) (neg2 b63) (neg2 b137) (neg2 b61) (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b21 : v 21 := u11x6 (d13584 v h) (neg2 b377) b576 b548 b508 b444 b443 (neg2 b75) b507 b19 (neg2 b86)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u8x8 (d15694 v h) b36 b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)

theorem d16538 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b173 : ¬ v 173 := u9x0 (d16535 v h) (neg2 b341) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b61 : v 61 := u10x1 (d16532 v h) b173 b477 (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b63 : ¬ v 63 := u13x0 (d16537 v h) (neg2 b86) (neg2 b137) (neg2 b61) (neg2 b341) (neg2 b275) b444 b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b21 : v 21 := u12x0 (d16531 v h) b63 (neg2 b341) (neg2 b275) b444 (neg2 b17) (neg2 b20) b507 b443 (neg2 b376) (neg2 b378) (neg2 b18)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u7x7 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b207 b206

theorem d16539 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 173 ∨ ¬ v 63 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u8x0 (d16538 v h) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : ¬ v 21 := u6x2 (d16256 v h) b323 (neg2 b20) (neg2 b68) (neg2 b376) (neg2 b18)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b3 : v 3 := u7x0 (d10011 v h) (neg2 b85) b280 b277 b276 b279 (neg2 b275)
  have b88 : ¬ v 88 := u7x1 (d10012 v h) b33 b280 b277 b276 b279 (neg2 b275)
  exact u9x9 (d13005 v h) (neg2 b10) b81 (neg2 b25) b263 b88 (neg2 b17) b258 (neg2 b3) (neg2 b60)

theorem d16540 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 207 ∨ ¬ v 25 ∨ ¬ v 477 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b341 : ¬ v 341 := u3x1 h.g35.c3118 (neg2 b582) b28
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b62 : v 62 := u8x2 (d16260 v h) b26 (neg2 b17) b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  exact u9x9 (d16488 v h) b347 b525 b517 (neg2 b62) (neg2 b20) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)

theorem d16541 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 63 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : v 477 := u8x0 (d16538 v h) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b323 : v 323 := u10x0 (d16539 v h) b173 (neg2 b63) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b21 : ¬ v 21 := u12x0 (d16540 v h) b207 (neg2 b25) (neg2 b477) (neg2 b17) (neg2 b20) b579 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34) (neg2 b40)

theorem d16542 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b477 : v 477 := u8x0 (d16538 v h) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b173 : v 173 := u9x0 (d16541 v h) (neg2 b63) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b341 : ¬ v 341 := u10x2 (d16534 v h) (neg2 b63) (neg2 b173) (neg2 b275) b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b21 : ¬ v 21 := u12x0 (d16540 v h) b207 (neg2 b25) (neg2 b477) (neg2 b17) (neg2 b20) b579 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b508 : v 508 := u7x6 (d16378 v h) (neg2 b379) (neg2 b63) b19 (neg2 b93) b507 b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u7x0 (d10011 v h) (neg2 b85) b280 b277 b276 b279 (neg2 b275)
  have b8 : v 8 := u7x0 (d10032 v h) (neg2 b85) b298 b295 (neg2 b293) b297 b294
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d16543 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 63 ∨ v 525 ∨ v 513 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 443 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b36 : ¬ v 36 := u8x3 (d14870 v h) b63 b444 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d16544 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b477 : v 477 := u8x0 (d16538 v h) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b63 : ¬ v 63 := u8x0 (d16542 v h) (neg2 b275) b444 b19 (neg2 b20) b70 b69 b476
  have b21 : v 21 := u11x0 (d16543 v h) b63 b525 b513 b444 (neg2 b17) (neg2 b20) b443 (neg2 b376) (neg2 b378) (neg2 b18)
  have b207 : v 207 := u12x1 (d16540 v h) (neg2 b21) (neg2 b25) (neg2 b477) (neg2 b17) (neg2 b20) b579 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  exact u3x3 (d10456 v h) (neg2 b60) b137 b138

theorem d16545 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 63 ∨ v 477 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b52 : ¬ v 52 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b207 : ¬ v 207 := u11x0 (d16504 v h) b173 (neg2 b7) b275 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b3 : v 3 := u7x0 (d10068 v h) (neg2 b85) b328 b325 b324 b327 (neg2 b323)
  have b8 : v 8 := u7x0 (d10088 v h) (neg2 b85) b342 b343 (neg2 b341) b345 b346
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d16546 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 477 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b173 : v 173 := u9x0 (d16545 v h) (neg2 b63) b477 b444 b19 (neg2 b20) b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b138 : ¬ v 138 := u4x1 (d9475 v h) (neg2 b17) (neg2 b25) (neg2 b94)
  have b281 : ¬ v 281 := u6x0 (d10213 v h) b26 b582 b579 (neg2 b94) b580
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b8 : ¬ v 8 := u10x1 (d13372 v h) (neg2 b10) b248 (neg2 b20) b257 b81 (neg2 b7) b258 (neg2 b60) b247
  exact u7x7 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345 b346

theorem d16547 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b63 : ¬ v 63 := u8x0 (d16546 v h) b477 b444 b19 (neg2 b20) b70 b69 b476
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b36 : ¬ v 36 := u8x3 (d14870 v h) b63 b444 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d16549 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 173 ∨ v 275 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b7 : ¬ v 7 := u11x2 (d16504 v h) (neg2 b207) b173 b275 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b8 : v 8 := u3x2 h.g12.c1038 (neg2 b207) (neg2 b85)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b2 : ¬ v 2 := u12x0 (d16235 v h) (neg2 b6) (neg2 b27) b389 (neg2 b26) (neg2 b20) (neg2 b8) b393 (neg2 b378) (neg2 b377) b59 (neg2 b18)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  exact u2x2 h.g23.c2081 (neg2 b386) b50

theorem d16550 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 63 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b477 : v 477 := u7x0 (d16547 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b207 : ¬ v 207 := u10x0 (d16549 v h) b173 b275 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  exact u3x3 h.g29.c2559 (neg2 b508) (neg2 b66) b40

theorem d16551 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u7x0 (d16547 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b173 : v 173 := u8x0 (d16550 v h) (neg2 b63) b444 b19 (neg2 b20) b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b473 : v 473 := u5x3 (d9949 v h) (neg2 b66) (neg2 b382) b24 b474
  have b48 : ¬ v 48 := u4x3 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45)
  exact u2x2 h.g27.c2396 (neg2 b473) b48

theorem d16552 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b275 : ¬ v 275 := u7x0 (d16544 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b477 : v 477 := u7x0 (d16547 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b63 : ¬ v 63 := u7x0 (d16551 v h) b444 b19 (neg2 b20) b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : ¬ v 33 := u10x0 (d13776 v h) b63 b21 b443 b444 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b36 : ¬ v 36 := u8x3 (d14870 v h) b63 b444 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  exact u3x3 h.g29.c2564 (neg2 b509) (neg2 b293) b36

theorem d16553 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 275 ∨ ¬ v 63 ∨ ¬ v 444 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b173 : ¬ v 173 := u10x1 (d16534 v h) (neg2 b63) (neg2 b341) (neg2 b275) b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b544 : v 544 := u8x1 (d15530 v h) (neg2 b21) (neg2 b17) (neg2 b275) (neg2 b341) (neg2 b20) (neg2 b85) (neg2 b10)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d16554 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u6x0 (d16552 v h) b19 (neg2 b20) b70 b69 b476
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b477 : v 477 := u10x0 (d16553 v h) (neg2 b275) (neg2 b63) (neg2 b444) b19 (neg2 b17) (neg2 b20) (neg2 b68) b69 b476
  have b207 : v 207 := u12x1 (d16540 v h) (neg2 b21) (neg2 b25) (neg2 b477) (neg2 b17) (neg2 b20) b579 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  exact u3x3 (d10456 v h) (neg2 b60) b137 b138

theorem d16555 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 275 ∨ v 63 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b552 : ¬ v 552 := u3x0 h.g32.c2803 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b299 : v 299 := u8x0 (d13775 v h) b36 b34 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b207 : v 207 := u4x2 (d10313 v h) b36 b208 b206
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  exact u6x6 (d10158 v h) (neg2 b299) b29 b554 b552 b551 (neg2 b87)

theorem d16556 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 86 ∨ ¬ v 341 ∨ v 21 ∨ ¬ v 275 ∨ v 63 ∨ v 548 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b347 : ¬ v 347 := u6x2 (d11688 v h) b21 b548 (neg2 b299) (neg2 b86) b19
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  exact u5x5 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517 b518

theorem d16557 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 341 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 275 ∨ v 63 ∨ v 548 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u15x0 (d16556 v h) (neg2 b86) (neg2 b341) b21 (neg2 b275) b63 b548 b19 (neg2 b17) (neg2 b20) b507 (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  exact u6x6 (d11688 v h) b21 b548 (neg2 b347) (neg2 b299) (neg2 b86) b19

theorem d16558 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 93 ∨ ¬ v 341 ∨ v 21 ∨ ¬ v 275 ∨ v 63 ∨ v 576 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 376 ∨ v 575 ∨ ¬ v 378 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  exact u5x5 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517 b518

theorem d16559 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 275 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u6x0 (d16554 v h) b19 (neg2 b20) b70 b69 b476
  have b21 : ¬ v 21 := u7x0 (d16555 v h) (neg2 b275) b63 (neg2 b20) b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b444 : v 444 := u6x0 (d16552 v h) b19 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b86 : ¬ v 86 := u14x0 (d16557 v h) (neg2 b341) (neg2 b18) b21 (neg2 b275) b63 b548 b19 (neg2 b17) (neg2 b20) b507 (neg2 b376) (neg2 b378) (neg2 b60)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u15x0 (d16558 v h) (neg2 b93) (neg2 b341) b21 (neg2 b275) b63 b576 (neg2 b17) (neg2 b20) b507 (neg2 b376) b575 (neg2 b378) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  exact u7x7 (d12906 v h) (neg2 b614) b477 b507 b475 b508 b509 b476

theorem d16560 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b526 : v 526 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b564 : ¬ v 564 := u3x0 h.g33.c2927 (neg2 b60) b50
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b349 : v 349 := u8x5 (d15901 v h) (neg2 b275) b564 b592 b620 (neg2 b347) b49 b348
  exact u2x2 h.g21.c1856 (neg2 b349) b83

theorem d16561 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u6x0 (d16554 v h) b19 (neg2 b20) b70 b69 b476
  have b444 : v 444 := u6x0 (d16552 v h) b19 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b21 : ¬ v 21 := u7x0 (d16555 v h) (neg2 b275) b63 (neg2 b20) b70 b69 b476
  have b477 : v 477 := u7x0 (d16559 v h) (neg2 b275) b19 (neg2 b20) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b526 : ¬ v 526 := u7x0 (d16560 v h) (neg2 b275) (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d16562 (v : Nat → Prop) (h : Inputs v) : ¬ v 525 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b525 : v 525 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b588 : ¬ v 588 := u3x0 h.g36.c3182 (neg2 b60) b42
  have b616 : ¬ v 616 := u3x0 h.g39.c3479 (neg2 b60) b42
  have b560 : ¬ v 560 := u3x0 h.g33.c2885 (neg2 b60) b42
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b96 : ¬ v 96 := u4x2 (d10466 v h) b41 (neg2 b323) b588
  have b103 : ¬ v 103 := u4x2 (d10468 v h) b41 (neg2 b323) b616
  have b89 : ¬ v 89 := u4x2 (d10464 v h) b41 (neg2 b323) b560
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d16563 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 21 ∨ v 63 ∨ v 576 ∨ v 548 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d16564 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u6x0 (d16552 v h) b19 (neg2 b20) b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b63 : ¬ v 63 := u6x0 (d16554 v h) b19 (neg2 b20) b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b275 : ¬ v 275 := u6x0 (d16561 v h) b19 (neg2 b20) b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : ¬ v 21 := u8x1 (d16438 v h) b275 (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b525 : ¬ v 525 := u7x0 (d16562 v h) (neg2 b323) (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b36 : ¬ v 36 := u9x0 (d16563 v h) b21 b63 b576 b548 (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b18)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b341 : ¬ v 341 := u2x1 h.g30.c2617 (neg2 b526)
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d16565 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 275 ∨ ¬ v 63 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b19 : v 19 := u5x0 (d16564 v h) (neg2 b20) b70 b69 b476
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b477 : ¬ v 477 := u12x3 (d16540 v h) (neg2 b21) b207 (neg2 b25) (neg2 b17) (neg2 b20) b579 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b60) (neg2 b18)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b287 : ¬ v 287 := u6x1 (d10212 v h) b27 b582 b579 (neg2 b94) b580
  have b444 : ¬ v 444 := u7x3 (d16440 v h) b173 (neg2 b63) (neg2 b19) (neg2 b21) (neg2 b68) (neg2 b60)
  have b445 : v 445 := u10x2 (d16473 v h) b477 b173 (neg2 b275) (neg2 b19) b444 (neg2 b20) (neg2 b58) b69 b476
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d16566 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 21 ∨ v 27 ∨ ¬ v 275 ∨ ¬ v 63 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b508 : ¬ v 508 := u10x0 (d16533 v h) (neg2 b63) b207 (neg2 b341) (neg2 b275) (neg2 b17) (neg2 b20) b475 b69 b476
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b33 : v 33 := u4x0 (d16199 v h) (neg2 b275) (neg2 b323) b508
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d16567 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 63 ∨ ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : v 19 := u5x0 (d16564 v h) (neg2 b20) b70 b69 b476
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b25 : v 25 := u4x0 (d16450 v h) (neg2 b275) (neg2 b323) b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b21 : ¬ v 21 := u7x0 (d16565 v h) (neg2 b275) (neg2 b63) (neg2 b20) b70 b69 b476
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b477 : v 477 := u11x0 (d16566 v h) b21 b27 (neg2 b275) (neg2 b63) (neg2 b323) (neg2 b17) (neg2 b20) (neg2 b58) b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b101 : ¬ v 101 := u8x7 (d12010 v h) (neg2 b335) b27 b476 b608 b475 b607 b28
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16568 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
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

theorem d16569 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b17 : v 17 := u5x0 (d16522 v h) (neg2 b20) b70 b69 b476
  have b19 : v 19 := u5x0 (d16564 v h) (neg2 b20) b70 b69 b476
  have b323 : v 323 := u9x0 (d16475 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b525 : ¬ v 525 := u7x0 (d16562 v h) (neg2 b323) (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b275 : v 275 := u9x0 (d16568 v h) (neg2 b19) (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b526 : ¬ v 526 := u7x0 (d16560 v h) (neg2 b275) (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b63 : ¬ v 63 := u6x1 (d16567 v h) (neg2 b275) (neg2 b20) b70 b69 b476
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d16570 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 277 ∨ ¬ v 52 ∨ v 62 ∨ ¬ v 49 ∨ ¬ v 477 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 63 ∨ v 20 ∨ ¬ v 68 ∨ v 294 ∨ v 276 ∨ ¬ v 75 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b295 : v 295 := u7x3 (d10031 v h) b20 (neg2 b86) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b616 : ¬ v 616 := u2x0 h.g39.c3477 (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b44 : ¬ v 44 := u4x1 h.g6.c563 (neg2 b41) (neg2 b49) (neg2 b52)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : v 280 := u7x2 (d10009 v h) b17 (neg2 b86) b277 b276 b279 (neg2 b275)
  have b45 : v 45 := u16x0 (d16227 v h) b279 (neg2 b21) b62 (neg2 b86) b243 b494 b20 (neg2 b25) (neg2 b275) b398 (neg2 b63) b444 (neg2 b68) (neg2 b376) (neg2 b18)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b29 : ¬ v 29 := u4x1 h.g5.c452 (neg2 b25) (neg2 b41) (neg2 b45)
  have b43 : v 43 := u5x0 (d10284 v h) (neg2 b335) (neg2 b103) b615 b616
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b27 : ¬ v 27 := u4x1 h.g5.c450 (neg2 b25) (neg2 b41) (neg2 b43)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  exact u3x3 h.g35.c3117 (neg2 b582) (neg2 b335) b27

theorem d16571 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 86 ∨ v 33 ∨ ¬ v 36 ∨ v 277 ∨ ¬ v 7 ∨ v 386 ∨ ¬ v 275 ∨ v 17 ∨ v 207 ∨ ¬ v 376 ∨ v 475 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b44 : v 44 := u13x3 (d15339 v h) (neg2 b208) b277 b17 (neg2 b86) (neg2 b275) (neg2 b508) b475 b242 b241 b276 b33 b476
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d16572 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 43 ∨ v 413 ∨ ¬ v 347 ∨ ¬ v 64 ∨ ¬ v 6 ∨ v 277 ∨ ¬ v 275 ∨ ¬ v 63 ∨ ¬ v 58 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b46 : ¬ v 46 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b43)
  have b616 : ¬ v 616 := u3x0 h.g39.c3483 (neg2 b64) b46
  have b588 : ¬ v 588 := u3x0 h.g36.c3186 (neg2 b64) b46
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  exact u11x11 (d15697 v h) (neg2 b347) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276

theorem d16573 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b61 : ¬ v 61 := u6x1 (d16481 v h) (neg2 b275) b19 b444 b17 (neg2 b68)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b62 : ¬ v 62 := u6x0 (d16220 v h) b578 b550 b20 (neg2 b293) (neg2 b378)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b36 : v 36 := u17x0 (d16570 v h) b277 (neg2 b52) b62 (neg2 b49) (neg2 b477) b444 (neg2 b21) (neg2 b275) b17 (neg2 b63) b20 (neg2 b68) b294 b276 (neg2 b75) (neg2 b18)
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b508 : ¬ v 508 := u14x0 (d16571 v h) (neg2 b86) b33 (neg2 b36) b277 (neg2 b7) b386 (neg2 b275) b17 b207 (neg2 b376) b475 (neg2 b60) b476
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b5 : ¬ v 5 := u7x1 (d15320 v h) (neg2 b374) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b414 : v 414 := u11x0 (d16572 v h) (neg2 b43) b413 (neg2 b347) (neg2 b64) (neg2 b6) b277 (neg2 b275) (neg2 b63) (neg2 b58) b276
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u9x9 (d16207 v h) b33 (neg2 b21) (neg2 b63) (neg2 b275) b508 (neg2 b414) (neg2 b329) b507 (neg2 b18)

theorem d16574 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b61 : ¬ v 61 := u6x1 (d16481 v h) (neg2 b275) b19 b444 b17 (neg2 b68)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b62 : ¬ v 62 := u6x0 (d16220 v h) b578 b550 b20 (neg2 b293) (neg2 b378)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b36 : v 36 := u17x0 (d16570 v h) b277 (neg2 b52) b62 (neg2 b49) (neg2 b477) b444 (neg2 b21) (neg2 b275) b17 (neg2 b63) b20 (neg2 b68) b294 b276 (neg2 b75) (neg2 b18)
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b173 : v 173 := u10x0 (d16573 v h) b444 (neg2 b21) (neg2 b275) b17 (neg2 b63) b19 b70 b69 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b508 : ¬ v 508 := u7x2 (d15449 v h) (neg2 b173) b445 (neg2 b477) b443 b444 b476
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b5 : ¬ v 5 := u7x1 (d15320 v h) (neg2 b374) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b89 : v 89 := u6x0 (d10007 v h) b280 b277 b276 b279 (neg2 b275)
  have b27 : v 27 := u8x1 (d12010 v h) (neg2 b335) b476 b608 b475 b607 b28 (neg2 b101)
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u7x7 (d10093 v h) (neg2 b89) b45 b352 (neg2 b347) b349 b351 b348

theorem d16576 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 347 ∨ v 508 ∨ v 509 ∨ ¬ v 550 ∨ ¬ v 21 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d16577 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d16578 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 63 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b3 : v 3 := u5x0 (d10476 v h) (neg2 b275) b546 b544 (neg2 b85)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b43) (neg2 b45)

theorem d16579 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 374 ∨ ¬ v 444 ∨ v 17 ∨ v 19 ∨ v 20 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  exact u8x8 (d11293 v h) b19 b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70

theorem d16580 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 390 ∨ v 386 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d16581 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ v 584 ∨ v 33 ∨ v 508 ∨ v 612 ∨ ¬ v 21 ∨ ¬ v 275 ∨ ¬ v 58 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b614 : ¬ v 614 := u7x0 (d16576 v h) (neg2 b347) b508 b509 (neg2 b550) (neg2 b21) (neg2 b382)
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b586 : v 586 := u5x2 (d10484 v h) (neg2 b275) b33 (neg2 b95) b584
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b39 : ¬ v 39 := u4x2 (d10696 v h) (neg2 b550) (neg2 b586) (neg2 b347)
  exact u5x5 (d10125 v h) b39 (neg2 b359) b509 b508 b507

theorem d16582 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ v 33 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ v 19 ∨ v 207 ∨ v 20 ∨ ¬ v 68 ∨ v 70 ∨ v 206 ∨ v 242 ∨ v 241 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b578 : v 578 := u8x5 (d11293 v h) b19 b17 (neg2 b374) b69 b550 (neg2 b444) b70
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b40 : v 40 := u5x0 (d12561 v h) (neg2 b382) b508 (neg2 b365) b509
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d16583 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b584 : v 584 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g36.c3141 (neg2 b584) (neg2 b60)
  have b37 : v 37 := u3x2 h.g36.c3144 (neg2 b584) (neg2 b63)
  exact u4x4 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d16584 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 584 ∨ v 508 ∨ v 612 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ v 19 ∨ v 20 ∨ ¬ v 68 ∨ v 70 ∨ ¬ v 75 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b550 : v 550 := u17x0 (d16582 v h) b33 b508 b612 (neg2 b444) (neg2 b21) (neg2 b275) b17 b19 b207 b20 (neg2 b68) b70 b206 b242 b241 b69
  exact u9x9 (d16581 v h) (neg2 b550) b584 b33 b508 b612 (neg2 b21) (neg2 b275) (neg2 b58) (neg2 b75)

theorem d16585 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 28 ∨ v 506 ∨ v 486 ∨ v 576 ∨ v 62 ∨ ¬ v 21 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b24 : v 24 := u11x0 (d6116 v h) b475 b607 b28 b575 b20 (neg2 b101) (neg2 b93) b576 b476 b608
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b48 : ¬ v 48 := u4x3 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b505 : ¬ v 505 := u2x0 h.g29.c2522 b48
  exact u5x5 (d9972 v h) b62 (neg2 b382) b32 b505 b506

theorem d16586 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 353 ∨ ¬ v 10 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 28 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 477 ∨ v 612 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 275 ∨ v 20 ∨ v 607 ∨ v 579 ∨ v 547 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b208 : v 208 := u11x0 (d16498 v h) b608 (neg2 b353) b207 b612 (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b607 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b23 : v 23 := u10x3 (d6133 v h) (neg2 b293) b28 b579 (neg2 b94) b547 b20 (neg2 b86) b548 b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d16587 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u9x0 (d16574 v h) (neg2 b21) (neg2 b275) b17 (neg2 b63) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b36 : v 36 := u10x0 (d16578 v h) b548 (neg2 b444) (neg2 b21) (neg2 b275) b17 (neg2 b63) b70 b69 b476
  have b341 : ¬ v 341 := u8x0 (d16579 v h) (neg2 b374) (neg2 b444) b17 b19 b20 b70 b69
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b508 : ¬ v 508 := u8x0 (d16580 v h) (neg2 b7) (neg2 b36) b390 b386 (neg2 b61) (neg2 b58) (neg2 b60)
  have b584 : ¬ v 584 := u5x0 (d16583 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b33 : v 33 := u14x0 (d16584 v h) b584 b508 b612 (neg2 b444) (neg2 b21) (neg2 b275) b17 b19 b20 (neg2 b68) b70 (neg2 b75) b69
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b93 : ¬ v 93 := u10x0 (d16585 v h) b28 b506 b486 b576 b62 (neg2 b21) b70 b69 b476
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b509 : ¬ v 509 := u19x0 (d16586 v h) (neg2 b353) (neg2 b10) (neg2 b85) (neg2 b86) b28 (neg2 b33) (neg2 b25) (neg2 b477) b612 b548 (neg2 b21) (neg2 b275) b20 b607 b579 b547 (neg2 b60) (neg2 b18)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b610 : ¬ v 610 := u3x0 h.g38.c3417 (neg2 b353) b30
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16588 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 20 ∨ v 547 ∨ v 443 ∨ v 475 ∨ v 575 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  exact u11x11 (d16413 v h) b19 b17 b576 b548 b444 b443 b547 b575 b20 b475 b476

theorem d16589 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 325 ∨ v 28 ∨ ¬ v 44 ∨ ¬ v 41 ∨ ¬ v 341 ∨ ¬ v 287 ∨ ¬ v 323 ∨ v 612 ∨ v 17 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b620 : ¬ v 620 := u2x0 h.g39.c3519 (neg2 b83)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b52 : ¬ v 52 := u4x3 h.g6.c563 (neg2 b41) (neg2 b44) (neg2 b49)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b328 : v 328 := u7x2 (d10065 v h) b17 (neg2 b86) b325 b324 b327 (neg2 b323)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b33 : v 33 := u3x2 h.g19.c1703 (neg2 b328) (neg2 b102)
  have b51 : v 51 := u5x0 (d10294 v h) (neg2 b287) (neg2 b104) b620 b619
  exact u4x4 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d16590 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 614 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 287 ∨ v 389 ∨ v 385 ∨ v 612 ∨ v 207 ∨ ¬ v 376 ∨ v 475 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b51 : ¬ v 51 := u8x2 (d16336 v h) (neg2 b34) (neg2 b7) (neg2 b35) b385 (neg2 b36) b59 (neg2 b376)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d16591 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 375 ∨ v 389 ∨ v 385 ∨ v 612 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b36 : v 36 := u13x0 (d16589 v h) b325 b28 (neg2 b44) (neg2 b41) (neg2 b341) (neg2 b287) (neg2 b323) b612 b17 b20 (neg2 b68) (neg2 b60)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b508 : ¬ v 508 := u15x0 (d16590 v h) b614 (neg2 b36) (neg2 b7) (neg2 b287) b389 b385 b612 b207 (neg2 b376) b475 (neg2 b377) b59 (neg2 b60) b476
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u5x5 (d8210 v h) (neg2 b445) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)

theorem d16592 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 7 ∨ v 477 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 323 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 63 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b546 : v 546 := u6x2 (d10138 v h) (neg2 b317) b16 b544 b543 (neg2 b85)
  have b8 : v 8 := u3x2 h.g31.c2739 (neg2 b546) (neg2 b341)
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b33 : ¬ v 33 := u12x8 (d15752 v h) (neg2 b3) (neg2 b8) b20 (neg2 b10) (neg2 b68) (neg2 b444) b477 b547 b241 b59 b476
  have b328 : v 328 := u13x5 (d16080 v h) (neg2 b3) b346 (neg2 b25) (neg2 b323) (neg2 b7) (neg2 b208) b20 b342 b17 (neg2 b8) (neg2 b341) (neg2 b68)
  exact u3x3 h.g19.c1703 (neg2 b328) (neg2 b102) b33

theorem d16593 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 61 ∨ v 389 ∨ v 385 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b51 : ¬ v 51 := u8x2 (d16336 v h) (neg2 b34) (neg2 b7) (neg2 b35) b385 (neg2 b36) b59 (neg2 b376)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5 b389

theorem d16594 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 508 ∨ v 477 ∨ v 548 ∨ v 550 ∨ ¬ v 323 ∨ v 612 ∨ ¬ v 21 ∨ ¬ v 63 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 75 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d16595 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 610 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 61 ∨ v 578 ∨ v 550 ∨ v 612 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b305 : ¬ v 305 := u11x3 (d16505 v h) b208 b608 b207 b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b311 : v 311 := u9x2 (d15857 v h) b19 b305 (neg2 b68) (neg2 b61) b550 b578 b547 b575
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d16597 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 21 ∨ ¬ v 63 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g35.c3100 (neg2 b580) (neg2 b60)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d16598 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b21 : v 21 := u10x0 (d16588 v h) b17 (neg2 b63) b19 b20 b547 b443 b475 b575 b476
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b275 : ¬ v 275 := u8x1 (d16587 v h) (neg2 b21) b17 (neg2 b63) b19 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b445 : ¬ v 445 := u14x0 (d16591 v h) (neg2 b375) b389 b385 b612 b17 (neg2 b63) b19 b20 (neg2 b68) (neg2 b378) b59 (neg2 b60) b476
  have b444 : v 444 := u4x3 (d10440 v h) b17 (neg2 b323) b445
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b36 : v 36 := u12x0 (d16592 v h) (neg2 b7) b477 b548 (neg2 b444) (neg2 b323) (neg2 b21) b17 (neg2 b63) b70 b69 b476
  have b508 : ¬ v 508 := u10x0 (d16593 v h) (neg2 b36) (neg2 b7) (neg2 b61) b389 b385 (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b33 : v 33 := u13x0 (d16594 v h) b508 b477 b548 b550 (neg2 b323) b612 (neg2 b21) (neg2 b63) b20 (neg2 b68) (neg2 b75) b476
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b208 : v 208 := u13x0 (d16595 v h) b610 (neg2 b33) (neg2 b25) (neg2 b61) b578 b550 b612 (neg2 b21) b19 b70 b69 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b580 : ¬ v 580 := u5x0 (d16597 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b38 : ¬ v 38 := u4x3 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33)
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b509 : ¬ v 509 := u3x0 h.g29.c2565 (neg2 b305) b38
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u6x6 (d10137 v h) b14 (neg2 b311) b546 b544 b543 (neg2 b85)

theorem d16599 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b86 : ¬ v 86 := u7x1 (d6884 v h) (neg2 b378) b475 (neg2 b62) b476 b19 b20
  have b93 : ¬ v 93 := u8x7 (d14333 v h) b19 b476 (neg2 b377) (neg2 b62) b20 b475 b443
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d16600 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 275 ∨ v 36 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b584 : ¬ v 584 := u5x0 (d16583 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b33 : v 33 := u8x6 (d16073 v h) b36 (neg2 b275) b584 b612 b242 b241 (neg2 b341)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  exact u8x8 (d15694 v h) b36 b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)

theorem d16601 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 36 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b341 : ¬ v 341 := u9x0 (d16600 v h) (neg2 b275) b36 (neg2 b21) (neg2 b17) (neg2 b63) (neg2 b58) (neg2 b60) (neg2 b18)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16602 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 546 ∨ v 544 ∨ ¬ v 10 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 36 ∨ v 548 ∨ v 612 ∨ ¬ v 21 ∨ v 20 ∨ v 547 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21) (neg2 b24)

theorem d16603 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ v 62 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b275 : ¬ v 275 := u9x0 (d16601 v h) b36 (neg2 b21) (neg2 b17) (neg2 b63) b62 (neg2 b58) (neg2 b60) (neg2 b18)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b341 : ¬ v 341 := u14x0 (d16602 v h) b546 b544 (neg2 b10) (neg2 b85) (neg2 b86) (neg2 b102) b36 b548 b612 (neg2 b21) b20 b547 b543
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16604 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 323 ∨ v 394 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b7 : ¬ v 7 := u8x1 (d16580 v h) (neg2 b508) (neg2 b36) b390 b386 (neg2 b61) (neg2 b58) (neg2 b60)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d16606 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 44 ∨ v 323 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ ¬ v 379 ∨ v 411 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b8 : v 8 := u3x2 h.g31.c2739 (neg2 b546) (neg2 b341)
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d16607 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 21 ∨ ¬ v 17 ∨ v 62 ∨ v 19 ∨ v 20 ∨ v 443 ∨ ¬ v 376 ∨ v 575 ∨ ¬ v 75 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : ¬ v 29 := u11x4 (d16429 v h) (neg2 b21) b62 b443 b575 b19 (neg2 b93) (neg2 b17) b20 (neg2 b376) (neg2 b18)
  exact u4x4 (d16465 v h) b208 b207 b29 (neg2 b75)

theorem d16608 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 323 ∨ ¬ v 353 ∨ ¬ v 275 ∨ ¬ v 172 ∨ ¬ v 36 ∨ v 548 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b508 : ¬ v 508 := u9x0 (d16604 v h) b323 b394 (neg2 b36) (neg2 b61) (neg2 b58) (neg2 b378) b59 (neg2 b60)
  have b44 : ¬ v 44 := u15x1 (d16606 v h) (neg2 b172) b323 (neg2 b341) (neg2 b275) (neg2 b444) (neg2 b21) (neg2 b17) (neg2 b63) (neg2 b379) b411 (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b509 : ¬ v 509 := u3x0 h.g29.c2565 (neg2 b305) b38
  exact u5x5 (d10120 v h) b38 (neg2 b353) b509 b508 b507

theorem d16609 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 544 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 172 ∨ ¬ v 36 ∨ v 548 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ v 62 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b323 : ¬ v 323 := u3x1 h.g31.c2736 (neg2 b546) b3
  have b341 : ¬ v 341 := u17x0 (d16608 v h) b323 (neg2 b353) (neg2 b275) (neg2 b172) (neg2 b36) b548 (neg2 b444) (neg2 b21) (neg2 b17) (neg2 b63) b20 (neg2 b58) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16610 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 323 ∨ ¬ v 21 ∨ ¬ v 17 ∨ ¬ v 63 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b494 : v 494 := u5x3 (d9961 v h) (neg2 b63) (neg2 b379) b493 b29
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d16611 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u6x0 (d16598 v h) (neg2 b63) b19 b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b36 : v 36 := u10x0 (d16603 v h) b548 (neg2 b21) (neg2 b17) (neg2 b63) b62 b20 (neg2 b68) (neg2 b60) (neg2 b18)
  have b93 : ¬ v 93 := u11x0 (d16607 v h) (neg2 b21) (neg2 b17) b62 b19 b20 b443 (neg2 b376) b575 (neg2 b75) (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b275 : ¬ v 275 := u17x0 (d16609 v h) b544 b3 (neg2 b85) (neg2 b172) (neg2 b36) b548 (neg2 b21) (neg2 b17) (neg2 b63) b62 b20 (neg2 b58) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b293 : v 293 := u8x0 (d16610 v h) (neg2 b323) (neg2 b21) (neg2 b17) (neg2 b63) (neg2 b58) b69 b476
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b493 : v 493 := u5x2 (d9961 v h) (neg2 b63) (neg2 b379) b494 b29
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16612 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u6x0 (d16611 v h) (neg2 b63) b19 b70 b69 b476
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b93 : ¬ v 93 := u9x8 (d13890 v h) (neg2 b63) b21 b443 b575 b20 b19 b475 b476
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d16613 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 341 ∨ v 444 ∨ v 17 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b612 : v 612 := u13x8 (d16589 v h) b36 b325 b28 (neg2 b44) (neg2 b41) (neg2 b341) (neg2 b287) (neg2 b323) b17 b20 (neg2 b68) (neg2 b60)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b24 : v 24 := u3x2 h.g32.c2767 (neg2 b548) (neg2 b66)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b620 : ¬ v 620 := u2x0 h.g39.c3519 (neg2 b83)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b52 : ¬ v 52 := u4x3 h.g6.c563 (neg2 b41) (neg2 b44) (neg2 b49)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  exact u2x2 h.g19.c1691 (neg2 b327) b97

theorem d16614 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 444 ∨ v 17 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b36 : v 36 := u8x0 (d16613 v h) (neg2 b341) b444 b17 b19 b70 b69 b476
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  exact u2x2 h.g19.c1691 (neg2 b327) b97

theorem d16615 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 277 ∨ v 28 ∨ ¬ v 275 ∨ v 386 ∨ v 402 ∨ ¬ v 477 ∨ v 486 ∨ v 444 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b295 : v 295 := u7x3 (d10031 v h) b20 (neg2 b86) b298 (neg2 b293) b297 b294
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b616 : ¬ v 616 := u2x0 h.g39.c3477 (neg2 b82)
  have b560 : ¬ v 560 := u2x0 h.g33.c2883 (neg2 b82)
  have b588 : ¬ v 588 := u2x0 h.g36.c3180 (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g5.c452 (neg2 b25) (neg2 b41) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b30 : v 30 := u3x2 h.g35.c3104 (neg2 b580) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g5.c453 (neg2 b25) (neg2 b30) (neg2 b41)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2122 (neg2 b401) b46

theorem d16616 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 93 ∨ v 51 ∨ v 5 ∨ ¬ v 52 ∨ ¬ v 7 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b202 : v 202 := u6x4 (d9852 v h) b79 (neg2 b77) b203 b204 b51
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b54 : v 54 := u2x1 h.g11.c995 (neg2 b202)
  exact u4x4 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52) (neg2 b54)

theorem d16617 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 86 ∨ v 44 ∨ v 277 ∨ ¬ v 275 ∨ v 17 ∨ v 20 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b208 : v 208 := u5x2 (d10322 v h) (neg2 b100) b20 b207 b206
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b279 : v 279 := u7x5 (d10009 v h) b17 (neg2 b86) b280 b277 b276 (neg2 b275)
  exact u2x2 h.g15.c1319 (neg2 b279) b96

theorem d16618 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 44 ∨ v 51 ∨ v 5 ∨ v 277 ∨ ¬ v 52 ∨ ¬ v 275 ∨ ¬ v 7 ∨ v 79 ∨ v 17 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b100 : ¬ v 100 := u8x0 (d16617 v h) (neg2 b86) b44 b277 (neg2 b275) b17 b20 (neg2 b60)
  have b93 : v 93 := u9x1 (d16616 v h) b100 b51 b5 (neg2 b52) (neg2 b7) b79 (neg2 b58) (neg2 b60)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b103 : ¬ v 103 := u5x1 (d10314 v h) b44 b208 b207 b206
  have b280 : v 280 := u7x2 (d10009 v h) b17 (neg2 b86) b277 b276 b279 (neg2 b275)
  exact u2x2 h.g15.c1326 (neg2 b280) b103

theorem d16619 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 17 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b77 : v 77 := u2x0 h.g18.c1653 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b341 : ¬ v 341 := u7x0 (d16614 v h) b444 b17 b19 b70 b69 b476
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b61 : ¬ v 61 := u6x1 (d16251 v h) b19 (neg2 b335) b20 (neg2 b293) (neg2 b378)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b1 : ¬ v 1 := u4x0 h.g1.c143 (neg2 b7) (neg2 b49) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g5.c479 (neg2 b25) (neg2 b49) (neg2 b52)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b36 : v 36 := u14x0 (d16615 v h) b277 b28 (neg2 b275) b386 b402 (neg2 b477) b486 b444 (neg2 b21) b19 b70 b69 b476
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b5 : ¬ v 5 := u7x1 (d15320 v h) (neg2 b374) (neg2 b36) (neg2 b335) (neg2 b293) b508 b33
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : ¬ v 44 := u4x3 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43)
  have b86 : ¬ v 86 := u13x0 (d16618 v h) b44 b51 b5 b277 (neg2 b52) (neg2 b275) (neg2 b7) b79 b17 b20 (neg2 b58) (neg2 b60)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  exact u4x4 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52) (neg2 b55)

theorem d16620 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 36 ∨ v 604 ∨ v 576 ∨ v 548 ∨ ¬ v 444 ∨ v 17 ∨ ¬ v 21 ∨ v 63 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b614 : ¬ v 614 := u7x0 (d16576 v h) (neg2 b347) b508 b509 (neg2 b550) (neg2 b21) (neg2 b382)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b544 : ¬ v 544 := u6x3 (d10931 v h) b414 b411 (neg2 b38) (neg2 b34) b413
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b606 : ¬ v 606 := u3x0 h.g38.c3376 (neg2 b353) b22
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b100 : ¬ v 100 := u5x2 (d10487 v h) (neg2 b275) b17 b604 b606
  have b8 : v 8 := u6x0 (d13319 v h) b544 b546 (neg2 b293) (neg2 b378) (neg2 b85)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b51 : ¬ v 51 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b52)
  exact u9x9 (d16616 v h) b100 b93 b51 b5 (neg2 b52) (neg2 b7) b79 (neg2 b58) (neg2 b60)

theorem d16621 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 44 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 341 ∨ ¬ v 323 ∨ v 346 ∨ ¬ v 102 ∨ ¬ v 208 ∨ v 17 ∨ v 63 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b327 : v 327 := u7x5 (d10065 v h) b17 (neg2 b86) b328 b325 b324 (neg2 b323)
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  exact u4x4 h.g6.c563 (neg2 b41) (neg2 b44) (neg2 b49) (neg2 b52)

theorem d16622 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 17 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u7x0 (d16619 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b275 : ¬ v 275 := u12x0 (d16620 v h) b36 b604 b576 b548 (neg2 b444) b17 (neg2 b21) b63 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b293 : ¬ v 293 := u6x0 (d10146 v h) b20 (neg2 b86) b548 b547 b550
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b33 : v 33 := u14x0 (d16621 v h) (neg2 b44) (neg2 b7) (neg2 b25) (neg2 b341) (neg2 b323) b346 (neg2 b102) (neg2 b208) b17 b63 b20 (neg2 b68) (neg2 b60)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b498 : v 498 := u5x4 (d9964 v h) b62 (neg2 b380) b30 b497
  have b54 : v 54 := u2x1 h.g28.c2503 (neg2 b498)
  have b49 : ¬ v 49 := u4x2 h.g6.c537 (neg2 b33) (neg2 b38) (neg2 b54)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b345 : v 345 := u7x5 (d10087 v h) b20 (neg2 b86) b342 b343 (neg2 b341) b346
  have b97 : v 97 := u2x1 h.g20.c1826 (neg2 b345)
  have b28 : v 28 := u3x2 h.g20.c1830 (neg2 b345) (neg2 b94)
  have b52 : v 52 := u3x2 h.g12.c1049 (neg2 b208) (neg2 b97)
  have b41 : ¬ v 41 := u4x2 h.g5.c451 (neg2 b25) (neg2 b28) (neg2 b44)
  have b11 : ¬ v 11 := u4x1 h.g1.c160 (neg2 b7) (neg2 b52) (neg2 b54)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b310 : v 310 := u6x2 (d10043 v h) b30 (neg2 b94) (neg2 b305) b307 b306
  have b103 : v 103 := u2x1 h.g17.c1552 (neg2 b310)
  have b616 : v 616 := u4x3 (d10468 v h) b41 (neg2 b323) (neg2 b103)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b42 : v 42 := u3x2 h.g39.c3479 (neg2 b616) (neg2 b60)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16624 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 38 ∨ ¬ v 7 ∨ v 386 ∨ ¬ v 36 ∨ ¬ v 376 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g6.c515 (neg2 b34) (neg2 b38) (neg2 b46)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d16625 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 353 ∨ ¬ v 7 ∨ ¬ v 275 ∨ v 386 ∨ v 402 ∨ ¬ v 36 ∨ ¬ v 444 ∨ v 17 ∨ ¬ v 21 ∨ v 508 ∨ v 19 ∨ v 20 ∨ v 70 ∨ ¬ v 60 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b34 : ¬ v 34 := u8x0 (d16624 v h) (neg2 b46) (neg2 b38) (neg2 b7) b386 (neg2 b36) (neg2 b376) (neg2 b60)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u14x14 (d16584 v h) b33 b584 b508 b612 (neg2 b444) (neg2 b21) (neg2 b275) b17 b19 b20 (neg2 b68) b70 (neg2 b75) b69

theorem d16626 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 610 ∨ v 28 ∨ ¬ v 293 ∨ ¬ v 21 ∨ v 207 ∨ v 607 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b608 : v 608 := u6x3 (d10264 v h) b28 (neg2 b293) b610 (neg2 b101) b607
  exact u3x3 h.g38.c3397 (neg2 b608) (neg2 b60) b26

theorem d16627 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 33 ∨ ¬ v 353 ∨ ¬ v 86 ∨ ¬ v 7 ∨ ¬ v 293 ∨ ¬ v 25 ∨ ¬ v 275 ∨ v 402 ∨ ¬ v 36 ∨ v 17 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b354 : ¬ v 354 := u2x0 h.g21.c1888 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b610 : ¬ v 610 := u3x0 h.g38.c3417 (neg2 b353) b30
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b44 : ¬ v 44 := u4x2 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b46)
  have b41 : ¬ v 41 := u4x2 h.g6.c509 (neg2 b33) (neg2 b38) (neg2 b46)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b208 : v 208 := u9x0 (d16626 v h) b610 b28 (neg2 b293) (neg2 b21) b207 b607 (neg2 b60) (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b358 : v 358 := u6x5 (d10099 v h) b30 (neg2 b94) b354 b355 (neg2 b353)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b298 : v 298 := u7x2 (d10031 v h) b20 (neg2 b86) b295 (neg2 b293) b297 b294
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b280 : v 280 := u7x2 (d10009 v h) b17 (neg2 b86) b277 b276 b279 (neg2 b275)
  have b52 : v 52 := u3x2 h.g17.c1467 (neg2 b298) (neg2 b104)
  have b49 : v 49 := u3x2 h.g15.c1332 (neg2 b280) (neg2 b104)
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d16628 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 7 ∨ ¬ v 477 ∨ v 494 ∨ v 486 ∨ v 482 ∨ ¬ v 275 ∨ v 390 ∨ v 386 ∨ v 402 ∨ ¬ v 36 ∨ ¬ v 444 ∨ v 17 ∨ ¬ v 21 ∨ v 508 ∨ v 62 ∨ v 19 ∨ v 20 ∨ v 70 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b33 : v 33 := u16x0 (d16625 v h) (neg2 b353) (neg2 b7) (neg2 b275) b386 b402 (neg2 b36) (neg2 b444) b17 (neg2 b21) b508 b19 b20 b70 (neg2 b60) b69
  have b38 : ¬ v 38 := u17x0 (d16627 v h) (neg2 b33) (neg2 b353) (neg2 b86) (neg2 b7) (neg2 b293) (neg2 b25) (neg2 b275) b402 (neg2 b36) b17 (neg2 b21) b20 (neg2 b68) b59 (neg2 b60) (neg2 b18)
  have b509 : v 509 := u5x2 (d10120 v h) b38 (neg2 b353) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b586 : ¬ v 586 := u3x0 h.g36.c3161 (neg2 b353) b38
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u8x2 (d10824 v h) b62 b481 b494 b493 (neg2 b33) b482 (neg2 b379)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b34 : ¬ v 34 := u4x0 h.g6.c512 (neg2 b35) (neg2 b42) (neg2 b43)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16629 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 17 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u7x0 (d16622 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b444 : v 444 := u7x0 (d16619 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b341 : ¬ v 341 := u8x0 (d16579 v h) (neg2 b374) (neg2 b444) b17 b19 b20 b70 b69
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b86 : ¬ v 86 := u22x0 (d16628 v h) (neg2 b7) (neg2 b477) b494 b486 b482 (neg2 b275) b390 b386 b402 (neg2 b36) (neg2 b444) b17 (neg2 b21) b508 b62 b19 b20 b70 (neg2 b60) (neg2 b18) b69
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b28 : v 28 := u10x1 (d16585 v h) (neg2 b93) b506 b486 b576 b62 (neg2 b21) b70 b69 b476
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16630 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 305 ∨ ¬ v 86 ∨ ¬ v 7 ∨ v 477 ∨ v 401 ∨ ¬ v 323 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 17 ∨ v 63 ∨ v 20 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b306 : ¬ v 306 := u2x0 h.g17.c1516 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  have b52 : ¬ v 52 := u4x2 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b54)
  have b97 : ¬ v 97 := u3x1 h.g12.c1049 (neg2 b208) b52
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b325 : v 325 := u7x3 (d10065 v h) b17 (neg2 b86) b328 b324 b327 (neg2 b323)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b1 : v 1 := u3x2 h.g19.c1678 (neg2 b325) (neg2 b58)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b46 : ¬ v 46 := u4x1 h.g6.c565 (neg2 b41) (neg2 b49) (neg2 b54)
  have b30 : ¬ v 30 := u4x1 h.g5.c481 (neg2 b25) (neg2 b49) (neg2 b54)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b197 : ¬ v 197 := u2x0 h.g11.c981 b46
  have b310 : v 310 := u6x2 (d10043 v h) b30 (neg2 b94) (neg2 b305) b307 b306
  have b580 : v 580 := u6x5 (d10211 v h) b30 (neg2 b305) b582 b579 (neg2 b94)
  have b103 : v 103 := u2x1 h.g17.c1552 (neg2 b310)
  have b27 : v 27 := u3x2 h.g35.c3101 (neg2 b580) (neg2 b61)
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b43 : ¬ v 43 := u4x3 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d16631 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 7 ∨ v 389 ∨ v 385 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b51 : ¬ v 51 := u8x2 (d16336 v h) (neg2 b34) (neg2 b7) (neg2 b35) b385 (neg2 b36) b59 (neg2 b376)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5 b389

theorem d16632 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 94 ∨ v 582 ∨ ¬ v 86 ∨ v 485 ∨ v 501 ∨ v 550 ∨ v 548 ∨ ¬ v 21 ∨ v 62 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b55 : ¬ v 55 := u4x3 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b50)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b502 : ¬ v 502 := u2x0 h.g29.c2514 b55
  exact u5x5 (d9968 v h) b62 (neg2 b381) b502 b31 b501

theorem d16633 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 17 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b444 : v 444 := u7x0 (d16619 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b36 : v 36 := u7x0 (d16622 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b323 : v 323 := u7x0 (d16629 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b33 : v 33 := u16x0 (d16630 v h) (neg2 b305) (neg2 b86) (neg2 b7) b477 b401 (neg2 b323) (neg2 b36) (neg2 b61) b17 b63 b20 (neg2 b68) b59 (neg2 b60) b476
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b208 : v 208 := u13x0 (d16595 v h) b610 (neg2 b33) (neg2 b25) (neg2 b61) b578 b550 b612 (neg2 b21) b19 b70 b69 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : ¬ v 29 := u13x0 (d16632 v h) (neg2 b94) b582 (neg2 b86) b485 b501 b550 b548 (neg2 b21) b62 (neg2 b58) (neg2 b60) (neg2 b18)
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b26 : v 26 := u3x2 h.g35.c3100 (neg2 b580) (neg2 b60)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b55 : ¬ v 55 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b53)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b502 : ¬ v 502 := u2x0 h.g29.c2514 b55
  exact u5x5 (d9968 v h) b62 (neg2 b381) b502 b31 b501

theorem d16634 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b444 : v 444 := u7x0 (d16619 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b36 : v 36 := u7x0 (d16622 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b323 : v 323 := u7x0 (d16629 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b86 : ¬ v 86 := u7x0 (d16633 v h) b17 (neg2 b21) b19 b70 b69 b476
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : v 610 := u13x1 (d16595 v h) b208 (neg2 b33) (neg2 b25) (neg2 b61) b578 b550 b612 (neg2 b21) b19 b70 b69 b476
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d16635 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 102 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 508 ∨ v 507 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d16636 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 102 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 508 ∨ v 62 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b341 : ¬ v 341 := u10x0 (d16635 v h) (neg2 b275) (neg2 b102) b36 (neg2 b17) (neg2 b21) b508 b507 (neg2 b60) (neg2 b18)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16637 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 323 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 62 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d16638 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b17 : v 17 := u6x0 (d16634 v h) (neg2 b21) b19 b70 b69 b476
  have b93 : ¬ v 93 := u11x0 (d16607 v h) (neg2 b21) (neg2 b17) b62 b19 b20 b443 (neg2 b376) b575 (neg2 b75) (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b275 : ¬ v 275 := u10x0 (d16636 v h) (neg2 b102) b36 (neg2 b17) (neg2 b21) b508 b62 (neg2 b58) (neg2 b60) (neg2 b18)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b293 : v 293 := u8x0 (d16637 v h) (neg2 b323) (neg2 b17) (neg2 b21) b62 (neg2 b58) b69 b476
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b614 : ¬ v 614 := u7x0 (d16576 v h) (neg2 b347) b508 b509 (neg2 b550) (neg2 b21) (neg2 b382)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  exact u3x3 h.g39.c3438 (neg2 b612) (neg2 b60) b34

theorem d16639 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ v 293 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b514 : v 514 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  exact u5x5 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26 b486

theorem d16640 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 293 ∨ v 481 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 62 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b26 : v 26 := u7x2 (d13481 v h) b293 b25 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  exact u2x2 h.g28.c2492 (neg2 b494) b53

theorem d16641 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b36 : v 36 := u6x0 (d16638 v h) (neg2 b21) b19 b70 b69 b476
  have b17 : v 17 := u6x0 (d16634 v h) (neg2 b21) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b514 : ¬ v 514 := u7x0 (d16639 v h) b293 (neg2 b17) (neg2 b21) (neg2 b58) b69 b476
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b25 : v 25 := u8x0 (d16640 v h) b293 b481 (neg2 b17) (neg2 b21) b62 (neg2 b58) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16642 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b17 : v 17 := u6x0 (d16634 v h) (neg2 b21) b19 b70 b69 b476
  have b93 : ¬ v 93 := u11x0 (d16607 v h) (neg2 b21) (neg2 b17) b62 b19 b20 b443 (neg2 b376) b575 (neg2 b75) (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b293 : v 293 := u7x0 (d16641 v h) (neg2 b275) (neg2 b21) b19 b70 b69 b476
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d16643 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b17 : v 17 := u6x0 (d16634 v h) (neg2 b21) b19 b70 b69 b476
  have b444 : v 444 := u9x4 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b443 b62 b20 (neg2 b376)
  have b93 : ¬ v 93 := u11x0 (d16607 v h) (neg2 b21) (neg2 b17) b62 b19 b20 b443 (neg2 b376) b575 (neg2 b75) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b275 : ¬ v 275 := u6x0 (d16642 v h) (neg2 b21) b19 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b293 : v 293 := u8x0 (d16637 v h) (neg2 b323) (neg2 b17) (neg2 b21) b62 (neg2 b58) b69 b476
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b26 : v 26 := u8x0 (d16260 v h) (neg2 b17) b62 b341 (neg2 b21) (neg2 b379) (neg2 b376) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b493 : v 493 := u5x2 (d9960 v h) b62 (neg2 b379) b494 b29
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d16644 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 36 ∨ v 533 ∨ v 405 ∨ ¬ v 7 ∨ v 63 ∨ ¬ v 381 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b406 : ¬ v 406 := u2x0 h.g24.c2136 b55
  have b534 : ¬ v 534 := u2x0 h.g30.c2640 b55
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d16645 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 86 ∨ ¬ v 55 ∨ v 582 ∨ v 610 ∨ v 612 ∨ v 614 ∨ ¬ v 33 ∨ ¬ v 25 ∨ v 485 ∨ v 548 ∨ v 550 ∨ v 207 ∨ v 607 ∨ v 579 ∨ v 547 ∨ ¬ v 376 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b208 : v 208 := u11x0 (d16505 v h) b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b50) (neg2 b55)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  exact u6x6 (d10144 v h) b23 (neg2 b311) (neg2 b86) b548 b547 b550

theorem d16646 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 55 ∨ v 582 ∨ v 610 ∨ ¬ v 9 ∨ ¬ v 29 ∨ v 612 ∨ v 614 ∨ ¬ v 33 ∨ ¬ v 25 ∨ v 529 ∨ v 389 ∨ v 385 ∨ v 485 ∨ v 548 ∨ ¬ v 61 ∨ v 550 ∨ v 63 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b26 : v 26 := u19x0 (d16645 v h) (neg2 b86) (neg2 b55) b582 b610 b612 b614 (neg2 b33) (neg2 b25) b485 b548 b550 b207 b607 b579 b547 (neg2 b376) (neg2 b60) (neg2 b18)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b386 : v 386 := u5x3 (d9715 v h) (neg2 b60) (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b27 : ¬ v 27 := u18x0 (d16506 v h) b207 (neg2 b305) (neg2 b50) b612 b582 b610 (neg2 b29) b614 (neg2 b25) (neg2 b9) (neg2 b33) b529 b389 b63 (neg2 b61) (neg2 b58) (neg2 b60)
  have b23 : ¬ v 23 := u4x1 h.g4.c404 (neg2 b18) (neg2 b50) (neg2 b55)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b311 : ¬ v 311 := u6x1 (d10144 v h) b23 (neg2 b86) b548 b547 b550
  have b208 : v 208 := u11x0 (d16505 v h) b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16647 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 17 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b444 : v 444 := u7x1 (d16614 v h) (neg2 b341) b17 b19 b70 b69 b476
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b275 : ¬ v 275 := u7x4 (d16279 v h) b19 b578 b550 b17 (neg2 b61) (neg2 b68)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b55 : v 55 := u8x0 (d16644 v h) (neg2 b36) b533 b405 (neg2 b7) b63 (neg2 b381) b59
  have b86 : ¬ v 86 := u22x0 (d16646 v h) (neg2 b55) b582 b610 (neg2 b9) (neg2 b29) b612 b614 (neg2 b33) (neg2 b25) b529 b389 b385 b485 b548 (neg2 b61) b550 b63 b207 (neg2 b58) (neg2 b60) (neg2 b18)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d16648 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 275 ∨ v 445 ∨ v 525 ∨ v 457 ∨ v 17 ∨ v 21 ∨ v 63 ∨ v 20 ∨ v 443 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d16649 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 42 ∨ ¬ v 33 ∨ ¬ v 61 ∨ ¬ v 25 ∨ v 490 ∨ v 62 ∨ ¬ v 377 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b43 : ¬ v 43 := u4x3 h.g6.c512 (neg2 b34) (neg2 b35) (neg2 b42)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  exact u5x5 (d9956 v h) b62 (neg2 b377) b490 b27 b489

theorem d16650 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 612 ∨ ¬ v 42 ∨ ¬ v 275 ∨ ¬ v 477 ∨ v 17 ∨ v 21 ∨ v 63 ∨ v 19 ∨ v 20 ∨ v 70 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b61 : v 61 := u11x0 (d16648 v h) (neg2 b275) b445 b525 b457 b17 b21 b63 b20 b443 (neg2 b378)
  have b347 : ¬ v 347 := u7x0 (d16496 v h) (neg2 b275) b19 (neg2 b61) b21 b17 (neg2 b68)
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b444 : v 444 := u6x3 (d16481 v h) (neg2 b275) (neg2 b61) b19 b17 (neg2 b68)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b323 : ¬ v 323 := u5x4 (d9479 v h) (neg2 b275) b17 b19 (neg2 b86)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b534 : ¬ v 534 := u8x0 (d15713 v h) (neg2 b374) b19 b21 b17 (neg2 b444) b70 b69
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b27 : ¬ v 27 := u16x0 (d16499 v h) (neg2 b353) b207 (neg2 b42) b612 (neg2 b9) (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b530 b390 b63 (neg2 b61) (neg2 b58) (neg2 b60)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b208 : v 208 := u11x0 (d16498 v h) b608 (neg2 b353) b207 b612 (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b607 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : v 23 := u10x3 (d6133 v h) (neg2 b293) b28 b579 (neg2 b94) b547 b20 (neg2 b86) b548 b580
  have b47 : ¬ v 47 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b533 : ¬ v 533 := u2x0 h.g30.c2637 b47
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d16651 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 477 ∨ v 490 ∨ v 486 ∨ v 17 ∨ v 21 ∨ v 63 ∨ v 62 ∨ v 19 ∨ v 20 ∨ v 70 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b61 : v 61 := u11x0 (d16648 v h) (neg2 b275) b445 b525 b457 b17 b21 b63 b20 b443 (neg2 b378)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b347 : ¬ v 347 := u7x0 (d16496 v h) (neg2 b275) b19 (neg2 b61) b21 b17 (neg2 b68)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b42 : v 42 := u8x0 (d16318 v h) (neg2 b33) (neg2 b25) b63 b518 b486 b62 (neg2 b376)
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b612 : ¬ v 612 := u9x0 (d16649 v h) (neg2 b42) (neg2 b33) (neg2 b61) (neg2 b25) b490 b62 (neg2 b377) (neg2 b60)
  have b86 : ¬ v 86 := u14x0 (d16650 v h) b612 (neg2 b42) (neg2 b275) (neg2 b477) b17 b21 b63 b19 b20 b70 (neg2 b60) (neg2 b18) b69
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b31 : ¬ v 31 := u4x1 h.g5.c426 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d16652 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b341 : ¬ v 341 := u6x0 (d16647 v h) b17 b19 b70 b69 b476
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b275 : ¬ v 275 := u14x0 (d16651 v h) (neg2 b477) b490 b486 b17 b21 b63 b62 b19 b20 b70 (neg2 b60) (neg2 b18) b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b444 : v 444 := u4x3 (d10440 v h) b17 (neg2 b323) b445
  have b61 : ¬ v 61 := u7x2 (d15864 v h) b19 b20 b550 b578 (neg2 b293) (neg2 b378)
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d16653 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 49 ∨ ¬ v 34 ∨ v 533 ∨ ¬ v 17 ∨ v 63 ∨ ¬ v 381 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b49)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b534 : ¬ v 534 := u2x0 h.g30.c2640 b55
  exact u5x5 (d9992 v h) b63 (neg2 b381) b39 b534 b533

theorem d16654 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 86 ∨ v 28 ∨ ¬ v 36 ∨ v 485 ∨ ¬ v 44 ∨ v 444 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 17 ∨ v 21 ∨ v 63 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b23 : ¬ v 23 := u8x0 (d16653 v h) (neg2 b49) (neg2 b34) b533 (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  exact u7x7 (d10087 v h) b20 (neg2 b86) b342 b343 (neg2 b341) b345 b346

theorem d16655 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 608 ∨ ¬ v 25 ∨ v 612 ∨ ¬ v 33 ∨ v 610 ∨ v 614 ∨ ¬ v 287 ∨ v 207 ∨ v 607 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u6x0 (d10268 v h) (neg2 b287) b610 b608 (neg2 b101) b607
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d16656 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 582 ∨ v 610 ∨ v 614 ∨ v 533 ∨ v 517 ∨ ¬ v 287 ∨ ¬ v 445 ∨ v 481 ∨ ¬ v 17 ∨ v 63 ∨ v 62 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 376 ∨ ¬ v 381 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b208 : v 208 := u11x0 (d16655 v h) b608 (neg2 b25) b612 (neg2 b33) b610 b614 (neg2 b287) b207 b607 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b50)
  have b534 : v 534 := u5x3 (d9992 v h) b63 (neg2 b381) b39 b533
  exact u2x2 h.g30.c2640 (neg2 b534) b55

theorem d16657 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 341 ∨ ¬ v 275 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b293 : ¬ v 293 := u2x1 h.g27.c2351 (neg2 b457)
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b28 : ¬ v 28 := u4x0 h.g5.c467 (neg2 b29) (neg2 b44) (neg2 b45)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b33 : ¬ v 33 := u19x0 (d16656 v h) b582 b610 b614 b533 b517 (neg2 b287) (neg2 b445) b481 (neg2 b17) b63 b62 b207 b607 b579 (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b18)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b86 : ¬ v 86 := u16x1 (d16654 v h) b33 b28 (neg2 b36) b485 (neg2 b44) b444 (neg2 b341) (neg2 b275) (neg2 b17) b21 b63 b20 (neg2 b68) (neg2 b60) (neg2 b18)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  exact u10x10 (d13112 v h) (neg2 b34) b100 b79 (neg2 b26) b192 b187 (neg2 b2) b194 (neg2 b60) b177

theorem d16658 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 586 ∨ v 614 ∨ ¬ v 36 ∨ v 485 ∨ v 299 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 275 ∨ ¬ v 17 ∨ v 63 ∨ v 207 ∨ ¬ v 376 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b34 : v 34 := u7x2 (d13734 v h) b299 b33 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d16659 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 582 ∨ v 610 ∨ ¬ v 25 ∨ ¬ v 33 ∨ v 614 ∨ v 485 ∨ v 501 ∨ v 548 ∨ v 550 ∨ ¬ v 17 ∨ v 62 ∨ v 207 ∨ v 607 ∨ v 579 ∨ v 547 ∨ ¬ v 376 ∨ ¬ v 381 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b208 : v 208 := u11x0 (d16505 v h) b608 b207 (neg2 b305) b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b55 : ¬ v 55 := u19x2 (d16645 v h) b26 (neg2 b86) b582 b610 b612 b614 (neg2 b33) (neg2 b25) b485 b548 b550 b207 b607 b579 b547 (neg2 b376) (neg2 b60) (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b502 : ¬ v 502 := u2x0 h.g29.c2514 b55
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b31 : v 31 := u5x3 (d9968 v h) b62 (neg2 b381) b502 b501
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  exact u4x4 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d16660 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 275 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b61 : v 61 := u7x0 (d16657 v h) (neg2 b341) (neg2 b275) b19 b70 b69 b476
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b33 : v 33 := u15x0 (d16658 v h) b586 b614 (neg2 b36) b485 b299 (neg2 b61) (neg2 b341) (neg2 b275) (neg2 b17) b63 b207 (neg2 b376) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b86 : ¬ v 86 := u20x0 (d16659 v h) b582 b610 (neg2 b25) (neg2 b33) b614 b485 b501 b548 b550 (neg2 b17) b62 b207 b607 b579 b547 (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b18)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d16661 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 53 ∨ ¬ v 299 ∨ ¬ v 52 ∨ ¬ v 293 ∨ ¬ v 58 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d16663 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 612 ∨ v 28 ∨ ¬ v 33 ∨ ¬ v 509 ∨ ¬ v 335 ∨ v 608 ∨ ¬ v 25 ∨ ¬ v 477 ∨ v 207 ∨ v 607 ∨ v 475 ∨ ¬ v 75 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u8x1 (d12010 v h) (neg2 b335) b476 b608 b475 b607 b28 (neg2 b101)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d16664 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 275 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b341 : ¬ v 341 := u6x0 (d16660 v h) (neg2 b275) b19 b70 b69 b476
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b208 : v 208 := u14x0 (d16663 v h) b612 b28 (neg2 b33) (neg2 b509) (neg2 b335) b608 (neg2 b25) (neg2 b477) b207 b607 b475 (neg2 b75) b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42)
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  exact u2x2 h.g30.c2637 (neg2 b533) b47

theorem d16665 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 21 ∨ v 19 ∨ v 20 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16666 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 33 ∨ v 534 ∨ ¬ v 42 ∨ ¬ v 17 ∨ v 63 ∨ ¬ v 381 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42)
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  exact u2x2 h.g30.c2637 (neg2 b533) b47

theorem d16667 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 23 ∨ v 612 ∨ v 28 ∨ ¬ v 33 ∨ ¬ v 509 ∨ v 548 ∨ v 580 ∨ v 608 ∨ ¬ v 25 ∨ ¬ v 477 ∨ v 20 ∨ v 607 ∨ v 579 ∨ v 547 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b94 : ¬ v 94 := u10x4 (d6133 v h) (neg2 b293) b28 b579 b23 b547 b20 (neg2 b86) b548 b580
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u11x11 (d16498 v h) b208 b608 (neg2 b353) b207 b612 (neg2 b25) (neg2 b33) (neg2 b477) (neg2 b509) b607 (neg2 b75)

theorem d16668 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b341 : ¬ v 341 := u6x0 (d16660 v h) (neg2 b275) b19 b70 b69 b476
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b444 : v 444 := u6x0 (d16664 v h) (neg2 b275) b19 b70 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b347 : ¬ v 347 := u7x0 (d16665 v h) (neg2 b61) (neg2 b293) b21 b19 b20 (neg2 b378)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b612 : ¬ v 612 := u9x0 (d16649 v h) (neg2 b42) (neg2 b33) (neg2 b61) (neg2 b25) b490 b62 (neg2 b377) (neg2 b60)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b37 : ¬ v 37 := u8x2 (d10824 v h) b62 b481 b494 b493 (neg2 b33) b482 (neg2 b379)
  have b23 : ¬ v 23 := u8x0 (d16666 v h) (neg2 b33) b534 (neg2 b42) (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b86 : ¬ v 86 := u16x0 (d16667 v h) b23 b612 b28 (neg2 b33) (neg2 b509) b548 b580 b608 (neg2 b25) (neg2 b477) b20 b607 b579 b547 (neg2 b75)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b610 : v 610 := u6x2 (d10264 v h) b28 (neg2 b293) b608 (neg2 b101) b607
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d16669 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 61 ∨ ¬ v 375 ∨ v 21 ∨ v 508 ∨ v 20 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b45 : ¬ v 45 := u5x1 (d16062 v h) (neg2 b375) (neg2 b347) (neg2 b44) (neg2 b341)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d16670 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 465 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 52 ∨ v 61 ∨ ¬ v 380 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  exact u5x5 (d9940 v h) b61 (neg2 b380) b22 b466 b465

theorem d16671 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 36 ∨ ¬ v 509 ∨ ¬ v 5 ∨ v 550 ∨ ¬ v 52 ∨ v 486 ∨ v 61 ∨ ¬ v 323 ∨ v 385 ∨ ¬ v 17 ∨ v 21 ∨ v 63 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b37 : ¬ v 37 := u4x1 h.g6.c551 (neg2 b36) (neg2 b52) (neg2 b53)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b38 : ¬ v 38 := u8x0 (d16670 v h) b465 (neg2 b34) (neg2 b36) (neg2 b52) b61 (neg2 b380) (neg2 b18)
  have b64 : ¬ v 64 := u9x0 (d15712 v h) b38 b614 b586 (neg2 b299) b37 b583 b242 b241
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b86 : ¬ v 86 := u5x1 (d10143 v h) b305 b548 b547 b550
  have b87 : ¬ v 87 := u5x4 (d10151 v h) b305 b554 b552 b551
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16672 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u5x0 (d16668 v h) b19 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b341 : ¬ v 341 := u10x0 (d16669 v h) b61 (neg2 b375) b21 b508 b20 b507 (neg2 b379) b443 (neg2 b378)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b28 : ¬ v 28 := u4x0 h.g5.c495 (neg2 b29) (neg2 b52) (neg2 b53)
  have b33 : v 33 := u17x0 (d16671 v h) (neg2 b36) (neg2 b509) (neg2 b5) b550 (neg2 b52) b486 b61 (neg2 b323) b385 (neg2 b17) b21 b63 b20 (neg2 b68) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b23 : ¬ v 23 := u8x0 (d16666 v h) (neg2 b33) b534 (neg2 b42) (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b208 : v 208 := u14x0 (d16663 v h) b612 b28 (neg2 b33) (neg2 b509) (neg2 b335) b608 (neg2 b25) (neg2 b477) b207 b607 b475 (neg2 b75) b476
  have b94 : ¬ v 94 := u6x4 (d10208 v h) b28 (neg2 b293) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16673 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u5x0 (d16672 v h) b19 b70 b69 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u5x0 (d16668 v h) b19 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b86 : ¬ v 86 := u20x0 (d16659 v h) b582 b610 (neg2 b25) (neg2 b33) b614 b485 b501 b548 b550 (neg2 b17) b62 b207 b607 b579 b547 (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b18)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d16674 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 293 ∨ ¬ v 61 ∨ v 19 ∨ v 20 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  exact u7x7 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)

theorem d16675 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 477 ∨ v 486 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 347 ∨ ¬ v 293 ∨ ¬ v 61 ∨ ¬ v 323 ∨ ¬ v 17 ∨ v 63 ∨ v 207 ∨ v 607 ∨ v 583 ∨ v 579 ∨ ¬ v 376 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b34 : v 34 := u7x3 (d13506 v h) b347 b33 b63 (neg2 b17) (neg2 b18) (neg2 b376)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16676 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b62 : ¬ v 62 := u6x0 (d16599 v h) b19 b20 (neg2 b68) (neg2 b378) b476
  have b63 : ¬ v 63 := u5x0 (d16612 v h) b19 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b21 : ¬ v 21 := u5x0 (d16643 v h) b19 b70 b69 b476
  have b17 : v 17 := u5x0 (d16652 v h) b19 b70 b69 b476
  have b275 : ¬ v 275 := u5x0 (d16668 v h) b19 b70 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b61 : v 61 := u5x0 (d16672 v h) b19 b70 b69 b476
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b293 : v 293 := u5x0 (d16673 v h) b19 b70 b69 b476
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : ¬ v 335 := u6x2 (d16251 v h) b19 (neg2 b61) b20 (neg2 b293) (neg2 b378)
  have b347 : ¬ v 347 := u7x0 (d16665 v h) (neg2 b61) (neg2 b293) b21 b19 b20 (neg2 b378)
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b341 : ¬ v 341 := u6x0 (d16674 v h) (neg2 b293) (neg2 b61) b19 b20 (neg2 b378)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b33 : v 33 := u18x0 (d16675 v h) (neg2 b477) b486 (neg2 b36) (neg2 b509) b347 (neg2 b293) (neg2 b61) (neg2 b323) (neg2 b17) b63 b207 b607 b583 b579 (neg2 b376) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  have b23 : ¬ v 23 := u8x0 (d16666 v h) (neg2 b33) b534 (neg2 b42) (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b37 : ¬ v 37 := u8x2 (d10824 v h) b62 b481 b494 b493 (neg2 b33) b482 (neg2 b379)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b86 : ¬ v 86 := u16x0 (d16667 v h) b23 b612 b28 (neg2 b33) (neg2 b509) b548 b580 b608 (neg2 b25) (neg2 b477) b20 b607 b579 b547 (neg2 b75)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b610 : v 610 := u6x2 (d10264 v h) b28 (neg2 b293) b608 (neg2 b101) b607
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d16677 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 21 ∨ v 28 ∨ ¬ v 41 ∨ ¬ v 323 ∨ v 385 ∨ ¬ v 7 ∨ v 17 ∨ ¬ v 44 ∨ ¬ v 287 ∨ ¬ v 341 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b36 : v 36 := u13x0 (d16589 v h) b325 b28 (neg2 b44) (neg2 b41) (neg2 b341) (neg2 b287) (neg2 b323) b612 b17 b20 (neg2 b68) (neg2 b60)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b508 : ¬ v 508 := u15x0 (d16590 v h) b614 (neg2 b36) (neg2 b7) (neg2 b287) b389 b385 b612 b207 (neg2 b376) b475 (neg2 b377) b59 (neg2 b60) b476
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  exact u4x4 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d16678 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 508 ∨ v 325 ∨ v 28 ∨ ¬ v 41 ∨ ¬ v 323 ∨ v 17 ∨ ¬ v 44 ∨ ¬ v 287 ∨ ¬ v 341 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b612 : v 612 := u13x8 (d16589 v h) b36 b325 b28 (neg2 b44) (neg2 b41) (neg2 b341) (neg2 b287) (neg2 b323) b17 b20 (neg2 b68) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  exact u4x4 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d16679 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 323 ∨ v 385 ∨ ¬ v 7 ∨ v 17 ∨ ¬ v 44 ∨ ¬ v 287 ∨ v 477 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g1.c115 (neg2 b7) (neg2 b41) (neg2 b44)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b63 : ¬ v 63 := u14x0 (d16677 v h) (neg2 b21) b28 (neg2 b41) (neg2 b323) b385 (neg2 b7) b17 (neg2 b44) (neg2 b287) (neg2 b341) b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b36 : v 36 := u15x0 (d16678 v h) b508 b325 b28 (neg2 b41) (neg2 b323) b17 (neg2 b44) (neg2 b287) (neg2 b341) (neg2 b19) b20 (neg2 b68) (neg2 b60) (neg2 b18)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d16680 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 477 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b21 : ¬ v 21 := u12x0 (d16679 v h) (neg2 b41) (neg2 b323) b385 (neg2 b7) b17 (neg2 b44) (neg2 b287) b477 b70 b69 b476
  have b508 : v 508 := u10x4 (d16669 v h) (neg2 b341) b61 (neg2 b375) b21 b20 b507 (neg2 b379) b443 (neg2 b378)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  exact u3x3 h.g26.c2313 (neg2 b445) (neg2 b305) b22

theorem d16681 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 21 ∨ v 389 ∨ ¬ v 19 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d16682 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 17 ∨ v 293 ∨ v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b514 : ¬ v 514 := u7x0 (d16639 v h) b293 (neg2 b17) (neg2 b21) (neg2 b58) b69 b476
  have b323 : v 323 := u10x0 (d16681 v h) (neg2 b21) b389 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b63 : ¬ v 63 := u8x4 (d16610 v h) b293 (neg2 b323) (neg2 b21) (neg2 b17) (neg2 b58) b69 b476
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u5x0 (d10362 v h) b29 b477 b476 b475
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  exact u8x8 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d16683 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 413 ∨ v 257 ∨ ¬ v 6 ∨ v 414 ∨ ¬ v 102 ∨ v 35 ∨ v 81 ∨ v 21 ∨ ¬ v 287 ∨ ¬ v 341 ∨ ¬ v 19 ∨ v 20 ∨ v 411 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d16684 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 36 ∨ v 38 ∨ v 544 ∨ v 3 ∨ ¬ v 10 ∨ ¬ v 85 ∨ v 33 ∨ ¬ v 63 ∨ ¬ v 341 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b8 : v 8 := u3x2 h.g31.c2739 (neg2 b546) (neg2 b341)
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b586 : ¬ v 586 := u3x0 h.g36.c3161 (neg2 b353) b38
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d16685 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 63 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 341 ∨ v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b413 : ¬ v 413 := u9x6 (d16001 v h) b548 (neg2 b86) b550 (neg2 b445) b20 b444 (neg2 b58) b476
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b36 : v 36 := u15x0 (d16683 v h) b413 b257 (neg2 b6) b414 (neg2 b102) b35 b81 b21 (neg2 b287) (neg2 b341) (neg2 b19) b20 b411 (neg2 b60)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b275 : ¬ v 275 := u10x0 (d16684 v h) (neg2 b36) b38 b544 b3 (neg2 b10) (neg2 b85) b33 (neg2 b63) (neg2 b341)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b612 : ¬ v 612 := u7x0 (d16082 v h) (neg2 b36) b409 b397 (neg2 b7) (neg2 b508) (neg2 b68)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  exact u15x15 (d16590 v h) (neg2 b508) b614 (neg2 b36) (neg2 b7) (neg2 b287) b389 b385 b612 b207 (neg2 b376) b475 (neg2 b377) b59 (neg2 b60) b476

theorem d16686 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 293 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b17 : v 17 := u6x0 (d16680 v h) b477 b61 b70 b69 b476
  have b21 : ¬ v 21 := u7x0 (d16682 v h) (neg2 b17) b293 b444 b70 b69 b476
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b508 : ¬ v 508 := u10x0 (d16685 v h) (neg2 b63) b21 (neg2 b17) (neg2 b44) (neg2 b341) b444 b70 b69 b476
  have b375 : ¬ v 375 := u10x2 (d16669 v h) (neg2 b341) b61 b21 b508 b20 b507 (neg2 b379) b443 (neg2 b378)
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b33 : v 33 := u6x5 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b102 : ¬ v 102 := u6x2 (d10749 v h) b37 (neg2 b63) b35 (neg2 b347) (neg2 b287)
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d16687 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 2 ∨ ¬ v 36 ∨ v 63 ∨ v 509 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 44 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  exact u5x5 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386 b2

theorem d16688 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b17 : v 17 := u6x0 (d16680 v h) b477 b61 b70 b69 b476
  have b21 : ¬ v 21 := u7x0 (d16682 v h) (neg2 b17) b293 b444 b70 b69 b476
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b63 : ¬ v 63 := u6x0 (d16686 v h) b293 b61 b70 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b375 : ¬ v 375 := u10x2 (d16669 v h) (neg2 b341) b61 b21 b508 b20 b507 (neg2 b379) b443 (neg2 b378)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u12x0 (d16687 v h) b2 (neg2 b36) b63 b509 b21 (neg2 b17) (neg2 b44) b444 (neg2 b58) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16689 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 323 ∨ ¬ v 19 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b389 : v 389 := u10x2 (d16681 v h) b323 (neg2 b21) (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b43)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d16690 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 17 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u5x0 (d16688 v h) b61 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b63 : v 63 := u11x7 (d16648 v h) b61 (neg2 b275) b445 b525 b457 b17 b21 b20 b443 (neg2 b378)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  exact u4x4 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d16691 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b293 : v 293 := u5x0 (d16688 v h) b61 b70 b69 b476
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b508 : ¬ v 508 := u6x0 (d16690 v h) b17 b61 b70 b69 b476
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  exact u4x4 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d16692 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 323 ∨ ¬ v 62 ∨ ¬ v 21 ∨ ¬ v 17 ∨ v 390 ∨ ¬ v 52 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b612 : ¬ v 612 := u5x0 (d16577 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b584 : ¬ v 584 := u5x0 (d16583 v h) (neg2 b21) (neg2 b63) (neg2 b60) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b275 : ¬ v 275 := u6x2 (d15352 v h) (neg2 b323) b584 b612 (neg2 b75) b33
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16693 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u5x0 (d16691 v h) b61 b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u5x0 (d16688 v h) b61 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b62 : v 62 := u9x6 (d16427 v h) (neg2 b21) (neg2 b17) (neg2 b18) (neg2 b379) b444 b443 b20 (neg2 b376)
  have b323 : v 323 := u9x1 (d16689 v h) (neg2 b21) (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b508 : ¬ v 508 := u13x0 (d16692 v h) (neg2 b323) (neg2 b62) (neg2 b21) (neg2 b17) b390 (neg2 b52) (neg2 b19) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b26 : ¬ v 26 := u14x1 (d16253 v h) (neg2 b21) (neg2 b323) b20 b508 b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) (neg2 b18) b476
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  exact u3x3 h.g28.c2435 (neg2 b477) (neg2 b275) b25

theorem d16694 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u5x0 (d16693 v h) b61 b70 b69 b476
  have b17 : v 17 := u5x0 (d16691 v h) b61 b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b293 : v 293 := u5x0 (d16688 v h) b61 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b375 : ¬ v 375 := u4x1 (d8200 v h) (neg2 b550) (neg2 b22) (neg2 b335)
  have b602 : ¬ v 602 := u3x0 h.g37.c3335 (neg2 b353) b12
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b99 : ¬ v 99 := u5x4 (d10486 v h) b3 (neg2 b275) b602 b600
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d16695 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 63 ∨ v 37 ∨ ¬ v 323 ∨ ¬ v 299 ∨ v 583 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  exact u7x7 (d15375 v h) b37 (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583

theorem d16696 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 37 ∨ ¬ v 323 ∨ ¬ v 299 ∨ ¬ v 17 ∨ ¬ v 335 ∨ ¬ v 19 ∨ v 583 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u7x0 (d16695 v h) (neg2 b63) b37 (neg2 b323) (neg2 b299) b583 (neg2 b75)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  exact u7x7 (d15375 v h) b37 (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583

theorem d16697 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 63 ∨ v 2 ∨ ¬ v 323 ∨ ¬ v 36 ∨ v 508 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 52 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  exact u5x5 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386 b2

theorem d16698 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b293 : v 293 := u5x0 (d16688 v h) b61 b70 b69 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b17 : v 17 := u5x0 (d16691 v h) b61 b70 b69 b476
  have b21 : ¬ v 21 := u5x0 (d16693 v h) b61 b70 b69 b476
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b508 : ¬ v 508 := u5x0 (d16694 v h) b61 b70 b69 b476
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b323 : v 323 := u8x0 (d16417 v h) (neg2 b52) b393 (neg2 b53) (neg2 b299) (neg2 b379) (neg2 b378) b59
  have b375 : v 375 := u7x0 (d16661 v h) (neg2 b53) (neg2 b299) (neg2 b52) (neg2 b293) (neg2 b58) b373
  have b37 : ¬ v 37 := u4x1 h.g6.c551 (neg2 b36) (neg2 b52) (neg2 b53)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b63 : ¬ v 63 := u9x0 (d16696 v h) b37 (neg2 b323) (neg2 b299) (neg2 b17) (neg2 b335) (neg2 b19) b583 (neg2 b75)
  have b33 : v 33 := u13x0 (d16697 v h) b63 b2 (neg2 b323) (neg2 b36) b508 b21 (neg2 b17) (neg2 b52) b444 (neg2 b58) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16699 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  exact u4x4 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d16703 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 287 ∨ ¬ v 21 ∨ ¬ v 341 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 20 ∨ v 507 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b243 : ¬ v 243 := u5x0 (d11680 v h) b36 b20 b136 (neg2 b61)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b37 : ¬ v 37 := u4x3 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  exact u3x3 h.g39.c3438 (neg2 b612) (neg2 b60) b34

theorem d16704 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 612 ∨ v 444 ∨ ¬ v 21 ∨ v 477 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b36 : v 36 := u10x0 (d16703 v h) (neg2 b287) (neg2 b21) (neg2 b341) (neg2 b61) (neg2 b19) b20 b507 (neg2 b60) (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b323 : v 323 := u9x1 (d16689 v h) (neg2 b21) (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b62 : v 62 := u13x7 (d16419 v h) b477 (neg2 b21) (neg2 b19) (neg2 b347) b444 (neg2 b377) b443 b20 b475 (neg2 b376) (neg2 b18) b476
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b208 : v 208 := u11x0 (d16655 v h) b608 (neg2 b25) b612 (neg2 b33) b610 b614 (neg2 b287) b207 b607 (neg2 b75)
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16705 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 21 ∨ v 477 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b323 : v 323 := u9x1 (d16689 v h) (neg2 b21) (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b36 : v 36 := u10x0 (d16703 v h) (neg2 b287) (neg2 b21) (neg2 b341) (neg2 b61) (neg2 b19) b20 b507 (neg2 b60) (neg2 b18)
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b509 : v 509 := u8x0 (d16704 v h) b612 b444 (neg2 b21) b477 b70 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d16707 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 21 ∨ v 293 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16708 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 293 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b444 : v 444 := u7x0 (d16705 v h) (neg2 b21) b477 b17 b70 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b29 : ¬ v 29 := u9x0 (d16707 v h) (neg2 b21) b293 (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b275 : ¬ v 275 := u8x3 (d16443 v h) b173 (neg2 b19) (neg2 b444) b550 b17 (neg2 b68) (neg2 b60)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16709 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 584 ∨ v 586 ∨ v 614 ∨ ¬ v 287 ∨ ¬ v 61 ∨ v 583 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : ¬ v 102 := u5x2 (d11437 v h) b35 (neg2 b61) b614 (neg2 b287)
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d16710 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 582 ∨ v 610 ∨ ¬ v 33 ∨ ¬ v 25 ∨ v 612 ∨ v 614 ∨ ¬ v 287 ∨ ¬ v 61 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b208 : v 208 := u11x0 (d16655 v h) b608 (neg2 b25) b612 (neg2 b33) b610 b614 (neg2 b287) b207 b607 (neg2 b75)
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d16711 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 21 ∨ v 477 ∨ v 17 ∨ v 508 ∨ ¬ v 61 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b612 : ¬ v 612 := u10x0 (d16631 v h) (neg2 b7) b389 b385 (neg2 b36) (neg2 b61) (neg2 b376) (neg2 b377) b59 (neg2 b60)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b27 : v 27 := u13x0 (d16710 v h) b582 b610 (neg2 b33) (neg2 b25) b612 b614 (neg2 b287) (neg2 b61) b207 b607 b579 (neg2 b75)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  exact u8x8 (d16709 v h) b35 b584 b586 b614 (neg2 b287) (neg2 b61) b583 (neg2 b75)

theorem d16713 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 586 ∨ v 614 ∨ v 509 ∨ ¬ v 444 ∨ v 578 ∨ v 550 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b385 : v 385 := u10x5 (d16050 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d16714 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 444 ∨ v 578 ∨ v 550 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b385 : v 385 := u10x5 (d16050 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b68) (neg2 b376) (neg2 b18) b69
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b173 : v 173 := u8x0 (d16443 v h) (neg2 b19) (neg2 b444) (neg2 b275) b550 b17 (neg2 b68) (neg2 b60)
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  exact u2x2 h.g24.c2133 (neg2 b405) b47

theorem d16715 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 37 ∨ ¬ v 33 ∨ v 586 ∨ v 614 ∨ ¬ v 25 ∨ v 485 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 583 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b299 : ¬ v 299 := u7x2 (d15372 v h) b35 b37 b614 b586 (neg2 b61) b583
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b34 : v 34 := u5x2 (d9977 v h) (neg2 b60) (neg2 b376) b517 b518
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d16716 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 293 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b21 : ¬ v 21 := u6x0 (d16708 v h) b293 b17 b70 b69 b476
  have b444 : v 444 := u12x0 (d16711 v h) b21 b477 b17 b508 (neg2 b61) b20 (neg2 b58) (neg2 b378) b59 (neg2 b60) b476
  have b323 : v 323 := u12x0 (d16714 v h) (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) b59 (neg2 b60) (neg2 b18) b69
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b33 : v 33 := u14x0 (d16713 v h) b586 b614 b509 (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) (neg2 b60) (neg2 b18) b69
  have b37 : ¬ v 37 := u8x2 (d10824 v h) b62 b481 b494 b493 (neg2 b33) b482 (neg2 b379)
  have b35 : v 35 := u14x0 (d16715 v h) b37 (neg2 b33) b586 b614 (neg2 b25) b485 (neg2 b61) (neg2 b19) b583 (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b281 : ¬ v 281 := u9x5 (d15692 v h) b34 b614 b586 b612 b584 b583 b242 b241
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b576 : ¬ v 576 := u6x0 (d12763 v h) b411 b413 (neg2 b444) b414 (neg2 b6)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  have b548 : ¬ v 548 := u8x0 (d15750 v h) (neg2 b299) b614 b586 b37 b583 (neg2 b444) b241
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d16717 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b21 : ¬ v 21 := u6x0 (d16708 v h) b293 b17 b70 b69 b476
  have b444 : v 444 := u12x0 (d16711 v h) b21 b477 b17 b508 (neg2 b61) b20 (neg2 b58) (neg2 b378) b59 (neg2 b60) b476
  have b509 : v 509 := u6x0 (d16716 v h) b293 b17 b70 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16718 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 37 ∨ ¬ v 299 ∨ ¬ v 335 ∨ ¬ v 61 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d16719 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u5x0 (d16717 v h) b17 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b35 : v 35 := u6x0 (d16718 v h) b37 (neg2 b299) (neg2 b335) (neg2 b61) b583
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16721 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 550 ∨ ¬ v 444 ∨ ¬ v 293 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b548 : v 548 := u6x3 (d10146 v h) (neg2 b293) b20 (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d16722 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u5x0 (d16719 v h) b17 b70 b69 b476
  have b293 : v 293 := u5x0 (d16717 v h) b17 b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b323 : v 323 := u12x0 (d16714 v h) (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) b59 (neg2 b60) (neg2 b18) b69
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b608 : v 608 := u6x3 (d10264 v h) b28 (neg2 b293) b610 (neg2 b101) b607
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b26 : v 26 := u3x2 h.g38.c3397 (neg2 b608) (neg2 b60)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d16723 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 444 ∨ ¬ v 293 ∨ v 17 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b323 : v 323 := u9x1 (d16689 v h) (neg2 b21) (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b548 : v 548 := u6x3 (d10146 v h) (neg2 b293) b20 (neg2 b86) b547 b550
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  exact u3x3 h.g26.c2305 (neg2 b444) (neg2 b64) b22

theorem d16724 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 7 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 323 ∨ v 398 ∨ ¬ v 477 ∨ ¬ v 293 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : v 608 := u6x3 (d10264 v h) b28 (neg2 b293) b610 (neg2 b101) b607
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b26 : v 26 := u3x2 h.g38.c3397 (neg2 b608) (neg2 b60)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d16725 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 33 ∨ ¬ v 323 ∨ v 398 ∨ ¬ v 477 ∨ ¬ v 293 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b25 : v 25 := u17x0 (d16724 v h) (neg2 b7) (neg2 b101) (neg2 b29) (neg2 b323) b398 (neg2 b477) (neg2 b293) (neg2 b61) (neg2 b19) b207 b607 b579 (neg2 b379) b59 (neg2 b60) (neg2 b18)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b608 : v 608 := u6x3 (d10264 v h) b28 (neg2 b293) b610 (neg2 b101) b607
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b26 : v 26 := u3x2 h.g38.c3397 (neg2 b608) (neg2 b60)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d16728 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 502 ∨ v 486 ∨ ¬ v 23 ∨ ¬ v 65 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 381 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b502 : ¬ v 502 := fun z => rejected (Or.inr (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b501 : v 501 := u5x4 (d9969 v h) (neg2 b65) (neg2 b381) b502 b31
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b47 : v 47 := u2x1 h.g28.c2511 (neg2 b501)
  exact u4x4 h.g4.c376 (neg2 b18) (neg2 b23) (neg2 b42) (neg2 b47)

theorem d16729 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 477 ∨ ¬ v 444 ∨ ¬ v 293 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : ¬ v 21 := u10x0 (d16723 v h) (neg2 b444) (neg2 b293) b17 (neg2 b19) b20 (neg2 b68) b59 (neg2 b60) (neg2 b18)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b323 : v 323 := u12x0 (d16714 v h) (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) b59 (neg2 b60) (neg2 b18) b69
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b341 : ¬ v 341 := u19x0 (d16725 v h) (neg2 b101) (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b323) b398 (neg2 b477) (neg2 b293) (neg2 b61) (neg2 b19) b207 b607 b579 (neg2 b379) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b27 : ¬ v 27 := u10x0 (d16728 v h) b502 b486 (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b18)
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b43)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b31 : v 31 := u5x3 (d9968 v h) b62 (neg2 b381) b502 b501
  exact u4x4 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d16730 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 323 ∨ ¬ v 444 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  exact u12x12 (d16714 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) b59 (neg2 b60) (neg2 b18) b69

theorem d16731 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 486 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 7 ∨ v 390 ∨ ¬ v 36 ∨ v 63 ∨ v 62 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b42 : v 42 := u8x0 (d16318 v h) (neg2 b33) (neg2 b25) b63 b518 b486 b62 (neg2 b376)
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  have b35 : v 35 := u5x2 (d9981 v h) (neg2 b61) (neg2 b377) b522 b521
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d16732 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 36 ∨ ¬ v 509 ∨ v 21 ∨ ¬ v 477 ∨ ¬ v 444 ∨ v 393 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b341 : ¬ v 341 := u12x0 (d16730 v h) b323 (neg2 b444) b17 (neg2 b61) (neg2 b19) b20 (neg2 b68) b59 (neg2 b60) (neg2 b18) b69
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b347 : v 347 := u14x0 (d16731 v h) b486 (neg2 b33) (neg2 b25) (neg2 b7) b390 (neg2 b36) b63 b62 (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u12x12 (d16714 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b61) (neg2 b19) (neg2 b68) b59 (neg2 b60) (neg2 b18) b69

theorem d16733 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 341 ∨ ¬ v 576 ∨ ¬ v 444 ∨ ¬ v 293 ∨ ¬ v 61 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  exact u6x6 (d12763 v h) (neg2 b576) b411 b413 (neg2 b444) b414 (neg2 b6)

theorem d16734 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 100 ∨ ¬ v 36 ∨ v 79 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  exact u10x10 (d13369 v h) b100 (neg2 b8) (neg2 b36) b79 (neg2 b7) b192 b182 b194 (neg2 b60) b177

theorem d16735 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 33 ∨ ¬ v 101 ∨ ¬ v 576 ∨ v 327 ∨ v 100 ∨ ¬ v 323 ∨ ¬ v 36 ∨ ¬ v 444 ∨ ¬ v 293 ∨ v 79 ∨ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b8 : v 8 := u7x0 (d16733 v h) (neg2 b341) (neg2 b576) (neg2 b444) (neg2 b293) (neg2 b61) b411
  have b86 : v 86 := u7x0 (d16734 v h) (neg2 b8) (neg2 b7) b100 (neg2 b36) b79 (neg2 b60)
  have b328 : v 328 := u7x2 (d10065 v h) b17 (neg2 b86) b325 b324 b327 (neg2 b323)
  have b25 : v 25 := u3x2 h.g19.c1702 (neg2 b328) (neg2 b101)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b608 : v 608 := u6x3 (d10264 v h) b28 (neg2 b293) b610 (neg2 b101) b607
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b26 : v 26 := u3x2 h.g38.c3397 (neg2 b608) (neg2 b60)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d16736 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b293 : v 293 := u5x0 (d16717 v h) b17 b70 b69 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b444 : v 444 := u5x0 (d16719 v h) b17 b70 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b477 : v 477 := u5x0 (d16722 v h) b17 b70 b69 b476
  have b21 : ¬ v 21 := u10x0 (d16723 v h) (neg2 b444) (neg2 b293) b17 (neg2 b19) b20 (neg2 b68) b59 (neg2 b60) (neg2 b18)
  have b509 : v 509 := u14x0 (d16729 v h) (neg2 b477) (neg2 b444) (neg2 b293) b17 (neg2 b61) (neg2 b19) b20 (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18) b69
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b323 : v 323 := u17x0 (d16732 v h) (neg2 b36) (neg2 b509) b21 (neg2 b477) (neg2 b444) b393 b17 (neg2 b61) (neg2 b19) b20 (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18) b69
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b614 : v 614 := u8x4 (d15369 v h) (neg2 b93) b21 (neg2 b477) b578 (neg2 b509) b575 (neg2 b444)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b341 : ¬ v 341 := u20x0 (d16735 v h) (neg2 b33) (neg2 b101) (neg2 b576) b327 b100 (neg2 b323) (neg2 b36) (neg2 b444) (neg2 b293) b79 b17 (neg2 b61) (neg2 b19) b207 (neg2 b58) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b27 : ¬ v 27 := u10x0 (d16728 v h) b502 b486 (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b376) (neg2 b381) (neg2 b60) (neg2 b18)
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b43)
  have b485 : ¬ v 485 := u2x0 h.g28.c2467 b42
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b31 : v 31 := u5x3 (d9968 v h) b62 (neg2 b381) b502 b501
  exact u4x4 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d16737 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 347 ∨ v 389 ∨ ¬ v 29 ∨ v 485 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b385 : v 385 := u5x2 (d9715 v h) (neg2 b60) (neg2 b376) b386 b2
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b43 : ¬ v 43 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42)
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  exact u8x8 (d15901 v h) (neg2 b275) b564 b592 b620 (neg2 b347) b349 b49 b348

theorem d16738 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b21 : ¬ v 21 := u7x0 (d16682 v h) (neg2 b17) b293 b444 b70 b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b323 : v 323 := u11x0 (d16737 v h) (neg2 b347) b389 (neg2 b29) b485 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b68) (neg2 b60) (neg2 b18)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  exact u14x14 (d16715 v h) b35 b37 (neg2 b33) b586 b614 (neg2 b25) b485 (neg2 b61) (neg2 b19) b583 (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)

theorem d16739 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u5x0 (d16738 v h) b444 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  exact u6x6 (d16718 v h) b35 b37 (neg2 b299) (neg2 b335) (neg2 b61) b583

theorem d16740 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 323 ∨ ¬ v 335 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 19 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16741 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b293 : v 293 := u5x0 (d16738 v h) b444 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : v 323 := u5x0 (d16739 v h) b444 b70 b69 b476
  have b509 : v 509 := u7x0 (d16740 v h) (neg2 b323) (neg2 b335) (neg2 b17) b508 (neg2 b19) b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b26 : ¬ v 26 := u14x1 (d16253 v h) (neg2 b21) (neg2 b323) b20 b508 b444 (neg2 b477) b507 (neg2 b379) b443 b475 (neg2 b378) (neg2 b18) b476
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d16742 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 347 ∨ v 21 ∨ ¬ v 509 ∨ ¬ v 323 ∨ v 390 ∨ ¬ v 477 ∨ v 486 ∨ ¬ v 293 ∨ ¬ v 17 ∨ v 508 ∨ ¬ v 61 ∨ v 207 ∨ v 607 ∨ v 583 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b63 : v 63 := u18x10 (d16675 v h) b33 (neg2 b477) b486 (neg2 b36) (neg2 b509) b347 (neg2 b293) (neg2 b61) (neg2 b323) (neg2 b17) b207 b607 b583 b579 (neg2 b376) (neg2 b60) (neg2 b18)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b37 : v 37 := u7x2 (d16695 v h) b33 (neg2 b63) (neg2 b323) (neg2 b299) b583 (neg2 b75)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b462 : v 462 := u5x4 (d9937 v h) (neg2 b63) (neg2 b379) b21 b461
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b52 : ¬ v 52 := u4x2 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b53)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d16743 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b293 : v 293 := u5x0 (d16738 v h) b444 b70 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b323 : v 323 := u5x0 (d16739 v h) b444 b70 b69 b476
  have b509 : v 509 := u7x0 (d16740 v h) (neg2 b323) (neg2 b335) (neg2 b17) b508 (neg2 b19) b507
  have b21 : ¬ v 21 := u5x0 (d16741 v h) b444 b70 b69 b476
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b33 : v 33 := u23x0 (d16742 v h) b347 b21 (neg2 b509) (neg2 b323) b390 (neg2 b477) b486 (neg2 b293) (neg2 b17) b508 (neg2 b61) b207 b607 b583 b579 (neg2 b379) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  exact u7x7 (d15587 v h) b35 b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583

theorem d16744 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 293 ∨ v 323 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b444 : v 444 := u4x0 (d16743 v h) b70 b69 b476
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b389 : v 389 := u11x2 (d16737 v h) b323 (neg2 b347) (neg2 b29) b485 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b68) (neg2 b60) (neg2 b18)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b588 : ¬ v 588 := u3x0 h.g36.c3182 (neg2 b60) b42
  have b616 : ¬ v 616 := u3x0 h.g39.c3479 (neg2 b60) b42
  have b560 : ¬ v 560 := u3x0 h.g33.c2885 (neg2 b60) b42
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b22 : ¬ v 22 := u7x0 (d16049 v h) (neg2 b43) (neg2 b19) (neg2 b2) b402 (neg2 b68) (neg2 b18)
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b349 : v 349 := u8x5 (d15901 v h) (neg2 b275) b564 b592 b620 (neg2 b347) b49 b348
  exact u2x2 h.g21.c1856 (neg2 b349) b83

theorem d16745 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 513 ∨ v 63 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d16746 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 586 ∨ v 614 ∨ ¬ v 102 ∨ ¬ v 275 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  exact u4x4 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d16747 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 323 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u4x0 (d16743 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b347 : v 347 := u10x0 (d16745 v h) b513 b63 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b293 : v 293 := u6x1 (d16744 v h) (neg2 b347) b323 b70 b69 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b8 : v 8 := u7x0 (d16733 v h) (neg2 b341) (neg2 b576) (neg2 b444) (neg2 b293) (neg2 b61) b411
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b86 : v 86 := u7x0 (d16734 v h) (neg2 b8) (neg2 b7) b100 (neg2 b36) b79 (neg2 b60)
  have b548 : v 548 := u6x3 (d10146 v h) (neg2 b293) b20 (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b33 : v 33 := u9x0 (d16746 v h) b586 b614 (neg2 b102) (neg2 b275) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d16748 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b444 : v 444 := u4x0 (d16743 v h) b70 b69 b476
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : ¬ v 21 := u9x0 (d16689 v h) b323 (neg2 b19) (neg2 b379) (neg2 b376) (neg2 b377) b59 (neg2 b60) (neg2 b18)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b347 : v 347 := u10x0 (d16745 v h) b513 b63 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b293 : v 293 := u6x1 (d16744 v h) (neg2 b347) b323 b70 b69 b476
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b477 : v 477 := u5x0 (d16747 v h) b323 b70 b69 b476
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b548 : v 548 := u6x3 (d10146 v h) (neg2 b293) b20 (neg2 b86) b547 b550
  have b22 : ¬ v 22 := u4x1 h.g3.c313 (neg2 b17) (neg2 b25) (neg2 b30)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  exact u3x3 h.g26.c2305 (neg2 b444) (neg2 b64) b22

theorem d16749 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b323 : v 323 := u4x0 (d16748 v h) b70 b69 b476
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b486 : v 486 := u5x4 (d9953 v h) (neg2 b60) (neg2 b376) b485 b26
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16750 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b293 : v 293 := u4x0 (d16749 v h) b70 b69 b476
  have b323 : v 323 := u4x0 (d16748 v h) b70 b69 b476
  have b444 : v 444 := u4x0 (d16743 v h) b70 b69 b476
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u6x6 (d10264 v h) b28 (neg2 b293) b610 b608 (neg2 b101) b607

theorem d16751 (v : Nat → Prop) (h : Inputs v) : v 299 ∨ v 35 ∨ v 34 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : ¬ v 299 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b518 : v 518 := u5x4 (d9977 v h) (neg2 b60) (neg2 b376) b34 b517
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16752 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 299 ∨ v 35 ∨ ¬ v 347 ∨ ¬ v 61 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d16753 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 293 ∨ ¬ v 323 ∨ ¬ v 444 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b508 : ¬ v 508 := u5x0 (d16699 v h) (neg2 b61) (neg2 b19) (neg2 b60) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b282 : ¬ v 282 := u2x0 h.g15.c1336 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b494 : ¬ v 494 := u2x0 h.g28.c2491 (neg2 b347)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b299 : v 299 := u9x0 (d16751 v h) b35 b34 (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b37 : v 37 := u6x0 (d16752 v h) (neg2 b299) b35 (neg2 b347) (neg2 b61) b583
  have b21 : ¬ v 21 := u4x1 h.g4.c340 (neg2 b17) (neg2 b33) (neg2 b37)
  have b481 : v 481 := u8x1 (d10824 v h) b62 (neg2 b37) b494 b493 (neg2 b33) b482 (neg2 b379)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b173 : v 173 := u8x0 (d16721 v h) b550 (neg2 b444) (neg2 b293) (neg2 b19) b20 (neg2 b68) (neg2 b60)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g6.c508 (neg2 b33) (neg2 b37) (neg2 b41)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b560 : ¬ v 560 := u3x0 h.g33.c2885 (neg2 b60) b42
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b89 : ¬ v 89 := u5x2 (d10169 v h) b45 (neg2 b347) b559 b560
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b6 : v 6 := u5x2 (d9905 v h) (neg2 b61) (neg2 b377) b422 b421
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b281 : ¬ v 281 := u6x1 (d10014 v h) b89 b286 b283 b282 b285
  have b413 : v 413 := u6x2 (d12763 v h) (neg2 b576) b411 (neg2 b444) b414 (neg2 b6)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d16754 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 509 ∨ ¬ v 477 ∨ ¬ v 323 ∨ ¬ v 61 ∨ ¬ v 19 ∨ v 583 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3141 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b102 : ¬ v 102 := u5x4 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b37 : v 37 := u6x0 (d10219 v h) (neg2 b299) b586 (neg2 b95) b584 b583
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d16755 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 29 ∨ ¬ v 299 ∨ v 482 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 61 ∨ v 583 ∨ ¬ v 376 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b347 : ¬ v 347 := u6x3 (d16752 v h) b37 (neg2 b299) b35 (neg2 b61) b583
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u2x2 h.g29.c2593 (neg2 b517) b42

theorem d16756 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 63 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 376 ∨ ¬ v 377 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b513 : v 513 := u10x1 (d16745 v h) b347 b63 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d16757 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b20 : ¬ v 20 := u4x0 (d16569 v h) b70 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b19 : v 19 := u4x0 (d16676 v h) b70 b69 b476
  have b61 : v 61 := u4x0 (d16698 v h) b70 b69 b476
  have b17 : v 17 := u4x0 (d16736 v h) b70 b69 b476
  have b444 : v 444 := u4x0 (d16743 v h) b70 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b323 : v 323 := u4x0 (d16748 v h) b70 b69 b476
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b293 : v 293 := u4x0 (d16749 v h) b70 b69 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b477 : v 477 := u4x0 (d16750 v h) b70 b69 b476
  have b509 : v 509 := u11x0 (d16753 v h) (neg2 b293) (neg2 b323) (neg2 b444) (neg2 b17) (neg2 b61) (neg2 b19) b20 (neg2 b68) (neg2 b60) (neg2 b18)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b33 : v 33 := u9x0 (d16754 v h) (neg2 b509) (neg2 b477) (neg2 b323) (neg2 b61) (neg2 b19) b583 (neg2 b60) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b21 : ¬ v 21 := u13x0 (d16755 v h) b35 (neg2 b33) (neg2 b29) (neg2 b299) b482 b62 (neg2 b17) (neg2 b61) b583 (neg2 b376) (neg2 b60) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b347 : v 347 := u10x0 (d16756 v h) b63 b34 (neg2 b17) (neg2 b61) (neg2 b19) (neg2 b376) (neg2 b377) (neg2 b60) (neg2 b18)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b37 : v 37 := u6x0 (d16752 v h) (neg2 b299) b35 (neg2 b347) (neg2 b61) b583
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b28 : ¬ v 28 := u4x0 h.g5.c439 (neg2 b29) (neg2 b36) (neg2 b37)
  have b7 : ¬ v 7 := u4x0 h.g1.c103 (neg2 b9) (neg2 b36) (neg2 b37)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  exact u7x7 (d16176 v h) b62 b25 b26 (neg2 b17) b341 (neg2 b376) (neg2 b18)

theorem d16758 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ v 393 ∨ v 7 ∨ v 394 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b568 : v 568 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u3x1 h.g34.c2976 (neg2 b568) b1
  have b62 : ¬ v 62 := u3x1 h.g34.c2979 (neg2 b568) b7
  have b378 : ¬ v 378 := u5x1 (d9718 v h) b59 b393 b394 b7
  exact u2x2 h.g27.c2401 b378 b62

theorem d16759 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 614 ∨ ¬ v 341 ∨ v 394 ∨ ¬ v 70 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b568 : ¬ v 568 := u5x0 (d16758 v h) b393 b7 b394 b1
  have b15 : v 15 := u6x0 (d10190 v h) (neg2 b317) b570 b567 b568 (neg2 b91)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b571 : v 571 := u6x4 (d10194 v h) (neg2 b317) b16 b574 b572 (neg2 b92)
  have b376 : ¬ v 376 := u3x1 h.g34.c3009 (neg2 b571) b4
  have b378 : ¬ v 378 := u3x1 h.g34.c3011 (neg2 b571) b8
  have b62 : ¬ v 62 := u5x0 (d9911 v h) b376 b8 b426 b425
  exact u2x2 h.g27.c2401 b378 b62

end Cached8101.AsymSevenEight
