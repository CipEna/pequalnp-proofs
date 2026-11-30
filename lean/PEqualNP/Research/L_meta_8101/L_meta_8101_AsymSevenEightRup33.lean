import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup32

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15669 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 50 ∨ v 481 ∨ v 485 ∨ v 68 ∨ v 477 ∨ ¬ v 376 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  exact u5x5 (d10408 v h) b49 (neg2 b77) b68 b69 b70

theorem d15670 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 445 ∨ ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b341 : v 341 := u10x0 (d15669 v h) (neg2 b50) b481 b485 b68 b477 (neg2 b376) b70 b69 b476
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  exact u11x11 (d15668 v h) (neg2 b341) (neg2 b20) b8 b445 (neg2 b10) b444 b477 b60 b18 b69 b476

theorem d15671 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 413 ∨ v 450 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15672 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 341 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 422 ∨ v 418 ∨ v 414 ∨ ¬ v 335 ∨ v 445 ∨ v 68 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 70 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b475 : ¬ v 475 := u2x0 h.g27.c2417 (neg2 b83)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b275 : ¬ v 275 := u6x0 (d15671 v h) (neg2 b413) b450 (neg2 b20) (neg2 b8) b61
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u4x2 (d10301 v h) (neg2 b83) b374 b373
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b43 : ¬ v 43 := u13x1 (d15492 v h) (neg2 b375) (neg2 b27) b418 (neg2 b20) (neg2 b335) b445 (neg2 b341) b477 b444 b60 (neg2 b378) b476
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15673 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 49 ∨ v 526 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 378 ∨ v 63 ∨ v 61 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2362 (neg2 b461) (neg2 b299)

theorem d15674 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 526 ∨ v 518 ∨ v 21 ∨ ¬ v 8 ∨ v 418 ∨ ¬ v 10 ∨ ¬ v 378 ∨ v 63 ∨ v 61 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inl z))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b3 : ¬ v 3 := u10x0 (d15673 v h) (neg2 b49) b526 b21 (neg2 b8) (neg2 b10) (neg2 b378) b63 b61 (neg2 b33)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d15675 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 445 ∨ ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u9x0 (d15670 v h) b445 (neg2 b10) b444 b477 b60 b18 b69 b476
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b49 : ¬ v 49 := u13x0 (d15674 v h) b526 b518 b21 (neg2 b8) b418 (neg2 b10) (neg2 b378) b63 b61 b60 (neg2 b33) b18
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b341 : ¬ v 341 := u16x1 (d15672 v h) b49 (neg2 b20) (neg2 b8) b422 b418 b414 (neg2 b335) b445 b68 b444 b477 b60 b70 b69 b476
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  exact u2x2 h.g27.c2417 (neg2 b475) (neg2 b83)

theorem d15676 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 68 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b29 : v 29 := u3x2 h.g27.c2421 (neg2 b475) (neg2 b379)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  exact u4x4 (d10472 v h) b3 (neg2 b72) b68 b69

theorem d15677 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : ¬ v 475 := u5x0 (d15676 v h) (neg2 b10) (neg2 b379) b68 b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b20 : ¬ v 20 := u9x0 (d15675 v h) b445 (neg2 b10) b444 b477 b60 b18 b69 b476
  exact u5x5 (d10346 v h) (neg2 b341) b20 b445 b443 b444

theorem d15678 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ v 413 ∨ ¬ v 445 ∨ v 526 ∨ ¬ v 10 ∨ ¬ v 378 ∨ v 63 ∨ v 68 ∨ v 60 ∨ ¬ v 33 ∨ v 373 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 (d10298 v h) (neg2 b78) b374 b375 b373

theorem d15679 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 445 ∨ ¬ v 341 ∨ ¬ v 10 ∨ ¬ v 378 ∨ v 508 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b507 : v 507 := u9x6 (d15649 v h) (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b445) (neg2 b10) (neg2 b341) b508 (neg2 b33)
  exact u3x3 h.g29.c2547 (neg2 b507) (neg2 b378) b36

theorem d15680 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 445 ∨ ¬ v 341 ∨ ¬ v 10 ∨ v 68 ∨ v 508 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b20 : ¬ v 20 := u13x0 (d15678 v h) (neg2 b8) b413 (neg2 b445) b526 (neg2 b10) (neg2 b378) b63 b68 b60 (neg2 b33) b373 b69
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b475 : ¬ v 475 := u5x0 (d15676 v h) (neg2 b10) (neg2 b379) b68 b69
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u9x0 (d15679 v h) (neg2 b17) (neg2 b8) (neg2 b445) (neg2 b341) (neg2 b10) (neg2 b378) b508 (neg2 b33)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b42) (neg2 b44)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b85 : ¬ v 85 := u8x5 (d14960 v h) b6 (neg2 b377) b4 b444 b544 b18 b60
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b49) (neg2 b51)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b93 : ¬ v 93 := u6x5 (d10203 v h) b19 (neg2 b287) b576 b578 b575
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b136 : v 136 := u4x2 (d10380 v h) b72 b137 b138
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d10330 v h) (neg2 b136) b172 b173

theorem d15681 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b508 : ¬ v 508 := u7x0 (d15639 v h) b444 b477 b60 b18 b69 b476
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b475 : ¬ v 475 := u5x0 (d15676 v h) (neg2 b10) (neg2 b379) b68 b69
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b445 : v 445 := u8x0 (d15677 v h) (neg2 b10) b444 b477 b60 b18 b69 b476
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b20 : ¬ v 20 := u13x0 (d15678 v h) (neg2 b8) b413 (neg2 b445) b526 (neg2 b10) (neg2 b378) b63 b68 b60 (neg2 b33) b373 b69
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b17 : ¬ v 17 := u11x0 (d15680 v h) (neg2 b445) (neg2 b341) (neg2 b10) b68 b508 b444 b60 b18 b69 b476
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  exact u2x2 h.g26.c2330 (neg2 b449) b41

theorem d15682 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 281 ∨ ¬ v 335 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b93 : ¬ v 93 := u8x7 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b172 : v 172 := u3x1 (d10780 v h) b173 b17
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d15683 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 35 ∨ ¬ v 377 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b27 : v 27 := u3x2 h.g27.c2420 (neg2 b475) (neg2 b377)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d15684 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 10 ∨ ¬ v 378 ∨ v 576 ∨ v 548 ∨ ¬ v 377 ∨ v 63 ∨ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b475 : ¬ v 475 := u4x0 (d15683 v h) (neg2 b35) (neg2 b377) (neg2 b33)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b20 : v 20 := u5x1 (d10346 v h) (neg2 b341) b445 b443 b444
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u11x11 (d15682 v h) (neg2 b36) (neg2 b20) (neg2 b35) (neg2 b281) (neg2 b335) b576 b548 b444 (neg2 b376) (neg2 b33) b18

theorem d15685 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 526 ∨ ¬ v 53 ∨ v 417 ∨ ¬ v 445 ∨ ¬ v 378 ∨ v 63 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b21 : ¬ v 21 := u7x2 (d15662 v h) (neg2 b17) (neg2 b20) (neg2 b53) b417 (neg2 b8) b60
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g30.c2613 (neg2 b525) b299

theorem d15686 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 8 ∨ v 394 ∨ ¬ v 42 ∨ v 526 ∨ v 386 ∨ v 413 ∨ ¬ v 445 ∨ ¬ v 378 ∨ v 63 ∨ v 68 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b36 : v 36 := u5x2 (d9984 v h) b63 (neg2 b378) b526 b525
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d15687 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : ¬ v 58 := u7x0 (d15664 v h) b444 b477 b60 b18 b69 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : ¬ v 10 := u7x0 (d15681 v h) b444 b477 b60 b18 b69 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b445 : v 445 := u13x0 (d15684 v h) b10 (neg2 b378) b576 b548 (neg2 b377) b63 b444 b477 b60 (neg2 b33) b18 b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b475 : ¬ v 475 := u4x0 (d15683 v h) (neg2 b35) (neg2 b377) (neg2 b33)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b8 : v 8 := u3x2 h.g25.c2193 (neg2 b414) (neg2 b341)
  have b17 : v 17 := u15x0 (d15686 v h) (neg2 b8) b394 (neg2 b42) b526 b386 b413 (neg2 b445) (neg2 b378) b63 b68 b60 (neg2 b33) b59 b69
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b20 : ¬ v 20 := u11x1 (d15685 v h) (neg2 b17) (neg2 b8) b526 (neg2 b53) b417 (neg2 b445) (neg2 b378) b63 b60 (neg2 b33)
  have b93 : ¬ v 93 := u6x5 (d10203 v h) b19 (neg2 b287) b576 b578 b575
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u4x4 (d10335 v h) b172 b173 (neg2 b414) (neg2 b445)

theorem d15689 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 35 ∨ v 434 ∨ ¬ v 3 ∨ ¬ v 380 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c520 (neg2 b35) (neg2 b38) (neg2 b43)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15690 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 438 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 381 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b44)
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  exact u2x2 h.g25.c2259 (neg2 b437) b47

theorem d15691 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 552 ∨ ¬ v 508 ∨ v 580 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 475 ∨ v 206 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b87 : ¬ v 87 := u5x4 (d10478 v h) b25 (neg2 b275) b554 b552
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d15692 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 614 ∨ v 586 ∨ v 612 ∨ v 584 ∨ ¬ v 281 ∨ v 583 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : ¬ v 95 := u6x3 (d10221 v h) (neg2 b281) b34 b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10278 v h) (neg2 b281) b34 b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15693 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 592 ∨ v 580 ∨ v 422 ∨ v 434 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 425 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b36 : ¬ v 36 := u4x1 h.g6.c518 (neg2 b35) (neg2 b43) (neg2 b44)
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b29 : ¬ v 29 := u13x0 (d15691 v h) b552 (neg2 b508) b580 (neg2 b21) (neg2 b3) (neg2 b275) (neg2 b20) (neg2 b10) (neg2 b341) b475 b206 b476
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b346 : v 346 := u6x5 (d10084 v h) b90 b342 b343 (neg2 b341) b345
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b102 : ¬ v 102 := u3x1 h.g21.c1838 (neg2 b346) b36
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15694 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 508 ∨ ¬ v 63 ∨ v 37 ∨ ¬ v 341 ∨ v 583 ∨ v 507 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : ¬ v 299 := u7x2 (d15375 v h) b37 (neg2 b63) b614 b586 (neg2 b75) b583
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d15695 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 434 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 380 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15697 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 277 ∨ v 588 ∨ v 560 ∨ v 616 ∨ v 45 ∨ ¬ v 275 ∨ v 587 ∨ v 559 ∨ v 615 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u5x2 (d10169 v h) b45 (neg2 b347) b559 b560
  have b96 : ¬ v 96 := u5x2 (d10225 v h) b45 (neg2 b347) b587 b588
  have b103 : ¬ v 103 := u5x2 (d10286 v h) b45 (neg2 b347) b615 b616
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 (d10007 v h) b89 b280 b277 b276 b279 (neg2 b275)

theorem d15698 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 62 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 425 ∨ ¬ v 10 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15699 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 78 ∨ ¬ v 34 ∨ ¬ v 299 ∨ v 552 ∨ ¬ v 36 ∨ v 580 ∨ ¬ v 63 ∨ ¬ v 3 ∨ v 414 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 579 ∨ v 551 ∨ v 206 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b608 : ¬ v 608 := u3x0 h.g38.c3400 (neg2 b63) b29
  have b101 : ¬ v 101 := u6x5 (d4425 v h) (neg2 b78) b26 b608 b414 b610
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15700 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 25 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 425 ∨ ¬ v 10 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b49 : ¬ v 49 := u12x0 (d15698 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b63) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  exact u2x2 h.g28.c2459 (neg2 b482) b49

theorem d15701 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 620 ∨ v 343 ∨ ¬ v 299 ∨ v 564 ∨ ¬ v 63 ∨ ¬ v 341 ∨ v 591 ∨ ¬ v 379 ∨ v 619 ∨ v 342 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b97 : ¬ v 97 := u5x1 (d8303 v h) b53 (neg2 b299) (neg2 b63) b591
  have b104 : ¬ v 104 := u5x2 (d10293 v h) (neg2 b299) b53 b620 b619
  have b90 : ¬ v 90 := u5x1 (d10912 v h) b53 b564 (neg2 b379) (neg2 b299)
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  exact u6x6 (d10084 v h) b90 b342 b343 (neg2 b341) b345 b346

theorem d15702 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 63 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b23 : ¬ v 23 := u8x0 (d15690 v h) b438 (neg2 b21) (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b381) b60
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b508 : ¬ v 508 := u18x0 (d15693 v h) b592 b580 b422 b434 (neg2 b21) (neg2 b3) (neg2 b275) (neg2 b425) (neg2 b20) (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b61) b60 (neg2 b33) b241 b476
  have b36 : v 36 := u8x0 (d15694 v h) b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b22 : ¬ v 22 := u8x0 (d15695 v h) b434 (neg2 b21) (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b380) b60
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b347 : ¬ v 347 := u11x0 (d15697 v h) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b85 : ¬ v 85 := u10x1 (d15565 v h) b544 (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10384 v h) (neg2 b63) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b25 : ¬ v 25 := u16x0 (d15699 v h) (neg2 b78) (neg2 b34) (neg2 b299) b552 (neg2 b36) b580 (neg2 b63) (neg2 b3) b414 (neg2 b10) (neg2 b341) b579 b551 b206 (neg2 b33)
  have b62 : v 62 := u12x0 (d15700 v h) b25 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b63) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b620 : ¬ v 620 := u5x0 (d14395 v h) (neg2 b63) (neg2 b21) (neg2 b62) (neg2 b20)
  have b53 : v 53 := u11x0 (d15701 v h) b620 b343 (neg2 b299) b564 (neg2 b63) (neg2 b341) b591 (neg2 b379) b619 b342
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  exact u6x6 (d10084 v h) b90 b342 b343 (neg2 b341) b345 b346

theorem d15703 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 550 ∨ v 578 ∨ v 17 ∨ ¬ v 275 ∨ ¬ v 68 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d15704 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 17 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 373 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b329 : v 329 := u15x0 (d15702 v h) (neg2 b63) (neg2 b275) b8 (neg2 b20) (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444) b60 (neg2 b33) b241 b373 b138 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b36 : v 36 := u8x0 (d15694 v h) b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b347 : ¬ v 347 := u11x0 (d15697 v h) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b89 : ¬ v 89 := u5x2 (d10168 v h) b42 (neg2 b329) b559 b560
  have b96 : ¬ v 96 := u5x2 (d10224 v h) b42 (neg2 b329) b587 b588
  have b103 : ¬ v 103 := u5x2 (d10285 v h) b42 (neg2 b329) b615 b616
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 (d10007 v h) b89 b280 b277 b276 b279 (neg2 b275)

theorem d15705 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 588 ∨ v 580 ∨ v 560 ∨ v 552 ∨ ¬ v 21 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 206 ∨ ¬ v 68 ∨ v 276 ∨ v 477 ∨ ¬ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b89 : ¬ v 89 := u5x2 (d10169 v h) b45 (neg2 b347) b559 b560
  have b96 : ¬ v 96 := u5x2 (d10225 v h) b45 (neg2 b347) b587 b588
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b87 : ¬ v 87 := u5x4 (d10478 v h) b25 (neg2 b275) b554 b552
  have b280 : v 280 := u6x1 (d10007 v h) b89 b277 b276 b279 (neg2 b275)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b101 : ¬ v 101 := u3x1 h.g15.c1330 (neg2 b280) b25
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15706 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 509 ∨ v 584 ∨ v 556 ∨ v 45 ∨ v 37 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 341 ∨ v 583 ∨ v 555 ∨ ¬ v 444 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b558 : ¬ v 558 := u3x0 h.g33.c2862 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  exact u4x4 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44) (neg2 b48)

theorem d15707 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 62 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 3 ∨ ¬ v 425 ∨ ¬ v 10 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15708 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 36 ∨ ¬ v 9 ∨ v 343 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 299 ∨ v 592 ∨ v 580 ∨ v 564 ∨ v 552 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 425 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 579 ∨ v 551 ∨ v 507 ∨ ¬ v 379 ∨ v 475 ∨ v 206 ∨ v 342 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b346 : v 346 := u6x5 (d10084 v h) b90 b342 b343 (neg2 b341) b345
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b94 : ¬ v 94 := u9x1 (d5713 v h) b507 b579 b475 b580 b476 b63 b28 b29
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b101 : ¬ v 101 := u3x1 h.g21.c1837 (neg2 b346) b28
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d15709 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 343 ∨ ¬ v 299 ∨ v 592 ∨ v 564 ∨ ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 591 ∨ ¬ v 379 ∨ v 619 ∨ v 342 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b97 : ¬ v 97 := u5x2 (d10237 v h) (neg2 b299) b53 b592 b591
  have b90 : ¬ v 90 := u5x1 (d10912 v h) b53 b564 (neg2 b379) (neg2 b299)
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b104 : ¬ v 104 := u5x2 (d10293 v h) (neg2 b299) b53 b620 b619
  have b346 : v 346 := u6x5 (d10084 v h) b90 b342 b343 (neg2 b341) b345
  exact u2x2 h.g20.c1833 (neg2 b346) b104

theorem d15710 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 329 ∨ v 63 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b22 : ¬ v 22 := u8x0 (d15695 v h) b434 (neg2 b21) (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b380) b60
  have b23 : ¬ v 23 := u8x0 (d15690 v h) b438 (neg2 b21) (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b381) b60
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b509 : v 509 := u18x0 (d15705 v h) b588 b580 b560 b552 (neg2 b21) b508 (neg2 b3) (neg2 b275) (neg2 b44) (neg2 b20) (neg2 b10) b206 (neg2 b68) b276 b477 (neg2 b33) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b85 : ¬ v 85 := u10x1 (d15565 v h) b544 (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b343 : ¬ v 343 := u3x0 h.g20.c1814 (neg2 b78) b8
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b36 : v 36 := u15x0 (d15706 v h) (neg2 b2) (neg2 b34) (neg2 b509) b584 b556 b45 b37 (neg2 b44) (neg2 b20) (neg2 b341) b583 b555 (neg2 b444) b241
  have b62 : v 62 := u27x0 (d15708 v h) (neg2 b36) (neg2 b9) b343 (neg2 b2) (neg2 b34) (neg2 b299) b592 b580 b564 b552 b63 (neg2 b3) (neg2 b275) (neg2 b425) (neg2 b10) (neg2 b341) b579 b551 b507 (neg2 b379) b475 b206 b342 (neg2 b376) (neg2 b33) b476
  have b49 : ¬ v 49 := u15x0 (d15709 v h) (neg2 b62) (neg2 b36) b343 (neg2 b299) b592 b564 (neg2 b3) (neg2 b10) (neg2 b341) b591 (neg2 b379) b619 b342 (neg2 b33)
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b346 : v 346 := u6x5 (d10084 v h) b90 b342 b343 (neg2 b341) b345
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b620 : v 620 := u4x3 (d10469 v h) b49 (neg2 b275) (neg2 b104)
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  exact u2x2 h.g25.c2270 (neg2 b441) b48

theorem d15711 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 21 ∨ v 422 ∨ v 508 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 275 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x0 h.g5.c467 (neg2 b29) (neg2 b44) (neg2 b45)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u8x8 (d15559 v h) b25 b608 b580 b207 b610 b582 (neg2 b275) b206

theorem d15712 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 38 ∨ v 614 ∨ v 586 ∨ ¬ v 299 ∨ v 37 ∨ v 583 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b584 : ¬ v 584 := u3x0 h.g36.c3145 (neg2 b64) b38
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15713 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 374 ∨ v 19 ∨ v 21 ∨ v 17 ∨ ¬ v 444 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b534 : v 534 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b359 : ¬ v 359 := u2x1 h.g30.c2639 (neg2 b534)
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u8x8 (d11293 v h) b19 b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70

theorem d15714 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 534 ∨ v 438 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 381 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inl z))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b533 : ¬ v 533 := u2x0 h.g30.c2637 b47
  have b14 : v 14 := u5x3 (d9920 v h) b60 (neg2 b381) b438 b437
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d15715 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 509 ∨ v 21 ∨ v 438 ∨ v 422 ∨ v 434 ∨ v 63 ∨ v 17 ∨ v 37 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b558 : ¬ v 558 := u3x0 h.g33.c2862 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b572 : ¬ v 572 := u3x0 h.g34.c3019 (neg2 b61) b6
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b85 : ¬ v 85 := u10x1 (d15565 v h) b544 (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b343 : ¬ v 343 := u3x0 h.g20.c1814 (neg2 b78) b8
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b64 : ¬ v 64 := u9x0 (d15712 v h) b38 b614 b586 (neg2 b299) b37 b583 b242 b241
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b534 : ¬ v 534 := u8x0 (d15713 v h) (neg2 b374) b19 b21 b17 (neg2 b444) b70 b69
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g6.c521 (neg2 b35) (neg2 b43) (neg2 b47)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  exact u6x6 (d10084 v h) b90 b342 b343 (neg2 b341) b345 b346

theorem d15716 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 36 ∨ ¬ v 299 ∨ v 63 ∨ v 37 ∨ ¬ v 44 ∨ ¬ v 20 ∨ v 583 ∨ ¬ v 380 ∨ ¬ v 444 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b529 : ¬ v 529 := u2x0 h.g30.c2626 b46
  have b530 : v 530 := u5x4 (d9988 v h) b63 (neg2 b380) b38 b529
  have b347 : v 347 := u2x1 h.g30.c2627 (neg2 b530)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  exact u9x9 (d15712 v h) (neg2 b64) b38 b614 b586 (neg2 b299) b37 b583 b242 b241

theorem d15717 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 374 ∨ ¬ v 36 ∨ ¬ v 299 ∨ v 21 ∨ v 17 ∨ v 37 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b534 : v 534 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b359 : ¬ v 359 := u2x1 h.g30.c2639 (neg2 b534)
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  have b19 : v 19 := u8x2 (d15713 v h) (neg2 b534) (neg2 b374) b21 b17 (neg2 b444) b70 b69
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d15718 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 17 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b63 : ¬ v 63 := u14x0 (d15704 v h) b17 (neg2 b275) b8 (neg2 b20) (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444) b60 (neg2 b33) b373 b18 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b21 : ¬ v 21 := u16x0 (d15710 v h) b329 b63 (neg2 b275) b8 (neg2 b20) (neg2 b10) (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b241 b373 b138 b476
  have b509 : v 509 := u15x0 (d15711 v h) b21 b422 b508 b17 (neg2 b3) (neg2 b275) (neg2 b44) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b36 : v 36 := u17x0 (d15715 v h) (neg2 b509) b21 b438 b422 b434 b63 b17 b37 (neg2 b3) b8 (neg2 b20) b477 b60 b18 b69 b476
  have b64 : ¬ v 64 := u11x0 (d15716 v h) (neg2 b36) (neg2 b299) b63 b37 (neg2 b44) (neg2 b20) b583 (neg2 b380) (neg2 b444) b241
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b85 : ¬ v 85 := u10x1 (d15565 v h) b544 (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b534 : ¬ v 534 := u11x0 (d15717 v h) (neg2 b374) (neg2 b36) (neg2 b299) b21 b17 b37 (neg2 b20) (neg2 b444) b70 b69
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g6.c525 (neg2 b36) (neg2 b44) (neg2 b47)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b62 : v 62 := u27x0 (d15708 v h) (neg2 b36) (neg2 b9) b343 (neg2 b2) (neg2 b34) (neg2 b299) b592 b580 b564 b552 b63 (neg2 b3) (neg2 b275) (neg2 b425) (neg2 b10) (neg2 b341) b579 b551 b507 (neg2 b379) b475 b206 b342 (neg2 b376) (neg2 b33) b476
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b49 : ¬ v 49 := u15x0 (d15709 v h) (neg2 b62) (neg2 b36) b343 (neg2 b299) b592 b564 (neg2 b3) (neg2 b10) (neg2 b341) b591 (neg2 b379) b619 b342 (neg2 b33)
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b346 : v 346 := u6x5 (d10084 v h) b90 b342 b343 (neg2 b341) b345
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b620 : v 620 := u4x3 (d10469 v h) b49 (neg2 b275) (neg2 b104)
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b52 : v 52 := u3x2 h.g39.c3523 (neg2 b620) (neg2 b62)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b56 : ¬ v 56 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b52)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b538 : ¬ v 538 := u2x0 h.g30.c2651 b56
  have b537 : ¬ v 537 := u2x0 h.g30.c2648 b48
  exact u5x5 (d9996 v h) b63 (neg2 b382) b40 b538 b537

theorem d15719 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : ¬ v 63 := u14x0 (d15704 v h) b17 (neg2 b275) b8 (neg2 b20) (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444) b60 (neg2 b33) b373 b18 b476
  have b329 : v 329 := u11x0 (d15718 v h) b17 (neg2 b275) b8 (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b522 : v 522 := u8x3 (d15644 v h) b43 b63 (neg2 b34) b390 (neg2 b2) (neg2 b377) b59
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b347 : v 347 := u2x1 h.g30.c2605 (neg2 b522)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b45 : v 45 := u11x5 (d15697 v h) (neg2 b347) b277 b588 b560 b616 (neg2 b275) b587 b559 b615 b276
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b28 : ¬ v 28 := u4x0 h.g5.c467 (neg2 b29) (neg2 b44) (neg2 b45)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d15720 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 438 ∨ v 63 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 526 ∨ ¬ v 378 ∨ ¬ v 381 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : ¬ v 47 := u8x1 (d10822 v h) (neg2 b20) (neg2 b23) (neg2 b17) b63 (neg2 b33) b526 (neg2 b378)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  exact u5x5 (d9920 v h) b60 (neg2 b381) b438 b14 b437

theorem d15721 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b17 : v 17 := u10x0 (d15719 v h) (neg2 b275) b8 (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b558 : ¬ v 558 := u3x0 h.g33.c2862 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b64 : ¬ v 64 := u9x0 (d15712 v h) b38 b614 b586 (neg2 b299) b37 b583 b242 b241
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b88 : ¬ v 88 := u6x5 (d10163 v h) b37 (neg2 b299) b558 b556 b555
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b23 : ¬ v 23 := u11x0 (d15720 v h) b438 b63 (neg2 b17) (neg2 b3) (neg2 b20) b526 (neg2 b378) (neg2 b381) b60 (neg2 b33)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  exact u2x2 h.g25.c2270 (neg2 b441) b48

theorem d15722 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 53 ∨ ¬ v 21 ∨ ¬ v 7 ∨ v 389 ∨ ¬ v 20 ∨ ¬ v 377 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d15723 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 93 ∨ ¬ v 323 ∨ ¬ v 7 ∨ v 397 ∨ v 389 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 20 ∨ ¬ v 10 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 60 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b19 : ¬ v 19 := u8x0 (d15722 v h) (neg2 b53) (neg2 b21) (neg2 b7) b389 (neg2 b20) (neg2 b377) b59
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b17 : v 17 := u3x2 h.g35.c3074 (neg2 b578) (neg2 b323)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d15724 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 184 ∨ v 194 ∨ v 21 ∨ ¬ v 173 ∨ v 192 ∨ v 182 ∨ ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 444 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b27 : v 27 := u4x1 (d15156 v h) (neg2 b173) b21 b29
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u9x1 (d13052 v h) (neg2 b33) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d15725 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b275 : ¬ v 275 := u9x0 (d15721 v h) b8 (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u16x0 (d15723 v h) (neg2 b93) (neg2 b323) (neg2 b7) b397 b389 (neg2 b281) (neg2 b44) (neg2 b20) (neg2 b10) (neg2 b379) (neg2 b377) (neg2 b61) b60 b59 b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b3 : ¬ v 3 := u11x0 (d15724 v h) b184 b194 b21 (neg2 b173) b192 b182 (neg2 b25) (neg2 b10) (neg2 b444) (neg2 b33)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b36 : ¬ v 36 := u4x1 h.g6.c507 (neg2 b33) (neg2 b41) (neg2 b44)
  have b17 : ¬ v 17 := u4x0 h.g4.c367 (neg2 b20) (neg2 b41) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g5.c451 (neg2 b25) (neg2 b41) (neg2 b44)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b544 : v 544 := u10x0 (d15565 v h) (neg2 b85) (neg2 b34) (neg2 b413) b546 b8 (neg2 b509) (neg2 b58) b60 b476
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b30 : v 30 := u3x2 h.g35.c3104 (neg2 b580) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d15726 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 329 ∨ ¬ v 281 ∨ v 45 ∨ v 36 ∨ v 17 ∨ v 37 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 341 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b64 : ¬ v 64 := u9x0 (d15712 v h) b38 b614 b586 (neg2 b299) b37 b583 b242 b241
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b555 : ¬ v 555 := u2x0 h.g32.c2827 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b534 : ¬ v 534 := u8x0 (d15713 v h) (neg2 b374) b19 b21 b17 (neg2 b444) b70 b69
  have b584 : v 584 := u15x4 (d15706 v h) b36 (neg2 b2) (neg2 b34) (neg2 b509) b556 b45 b37 (neg2 b44) (neg2 b20) (neg2 b341) b583 b555 (neg2 b444) b241
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  have b65 : v 65 := u2x1 h.g36.c3138 (neg2 b584)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d15727 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 281 ∨ v 45 ∨ v 36 ∨ v 17 ∨ v 37 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u17x0 (d15726 v h) b329 (neg2 b281) b45 b36 b17 b37 (neg2 b3) b21 (neg2 b20) (neg2 b341) (neg2 b444) b60 (neg2 b33) b241 b70 b69
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b27 : v 27 := u5x4 (d6339 v h) (neg2 b61) b136 b36 b6
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d15728 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 45 ∨ v 36 ∨ v 17 ∨ v 37 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b329 : v 329 := u14x0 (d15727 v h) (neg2 b281) b45 b36 b17 b37 (neg2 b3) b21 (neg2 b20) b477 b60 b18 b69 b476
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d15729 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 299 ∨ v 614 ∨ v 586 ∨ v 36 ∨ v 37 ∨ v 583 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b584 : ¬ v 584 := u3x0 h.g36.c3143 (neg2 b62) b36
  have b102 : ¬ v 102 := u5x4 (d10275 v h) b37 (neg2 b299) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15730 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 481 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u8x0 (d15725 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b281 : ¬ v 281 := u13x0 (d15728 v h) b45 b36 b17 b37 (neg2 b3) b21 (neg2 b20) b477 b60 b18 b69 b476
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b62 : ¬ v 62 := u9x0 (d15729 v h) (neg2 b299) b614 b586 b36 b37 b583 b242 b241
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15731 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 184 ∨ ¬ v 93 ∨ v 182 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ ¬ v 275 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20) (neg2 b23)

theorem d15732 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u8x0 (d15725 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b3 : ¬ v 3 := u9x0 (d15730 v h) b481 (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b323 : ¬ v 323 := u2x1 h.g25.c2206 (neg2 b418)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b17 : v 17 := u13x0 (d15731 v h) b184 (neg2 b93) b182 (neg2 b374) b550 b578 (neg2 b275) (neg2 b8) (neg2 b20) (neg2 b444) b70 b69
  have b525 : v 525 := u7x2 (d10839 v h) (neg2 b20) b63 (neg2 b49) (neg2 b17) (neg2 b33) (neg2 b378)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b576 : v 576 := u6x2 (d10206 v h) b21 (neg2 b299) b578 b575 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d15733 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b8 : v 8 := u8x0 (d15725 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b275 : ¬ v 275 := u8x0 (d15732 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b481 : v 481 := u9x1 (d15730 v h) (neg2 b3) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  exact u2x2 h.g28.c2454 (neg2 b481) b293

theorem d15734 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b8 : v 8 := u8x0 (d15725 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b275 : ¬ v 275 := u8x0 (d15732 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b3 : ¬ v 3 := u8x0 (d15733 v h) (neg2 b20) (neg2 b10) b477 b60 b18 b69 b476
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : v 304 := u6x5 (d10035 v h) b89 (neg2 b299) b301 b300 b303
  have b103 : v 103 := u2x1 h.g17.c1506 (neg2 b304)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  exact u4x4 h.g6.c508 (neg2 b33) (neg2 b37) (neg2 b41) (neg2 b45)

theorem d15735 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 2 ∨ v 375 ∨ ¬ v 36 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 207 ∨ v 62 ∨ ¬ v 10 ∨ v 579 ∨ ¬ v 379 ∨ v 475 ∨ v 206 ∨ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b25 : v 25 := u12x1 (d15700 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b63) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u6x6 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94) b580

theorem d15736 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 36 ∨ ¬ v 63 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 207 ∨ v 62 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 206 ∨ v 242 ∨ v 342 ∨ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b509 : ¬ v 509 := u19x0 (d15735 v h) (neg2 b2) b375 (neg2 b36) (neg2 b63) (neg2 b3) (neg2 b425) b207 b62 (neg2 b10) b579 (neg2 b379) b475 b206 b477 (neg2 b376) (neg2 b33) b373 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b34 : v 34 := u9x0 (d15692 v h) b614 b586 b612 b584 (neg2 b281) b583 b242 b241
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b97 : ¬ v 97 := u5x2 (d10234 v h) (neg2 b281) b50 b592 b591
  have b90 : ¬ v 90 := u5x2 (d10178 v h) (neg2 b281) b50 b564 b563
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  exact u6x6 (d10084 v h) b90 b342 b343 (neg2 b341) b345 b346

theorem d15737 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 508 ∨ ¬ v 3 ∨ v 414 ∨ v 20 ∨ ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b347 : ¬ v 347 := u5x0 (d10362 v h) b29 b477 b476 b475
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d15738 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 375 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 207 ∨ v 62 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 342 ∨ ¬ v 75 ∨ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b36 : v 36 := u8x0 (d15694 v h) b508 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)
  exact u19x19 (d15736 v h) b375 (neg2 b36) (neg2 b63) b508 (neg2 b3) (neg2 b425) b207 b62 (neg2 b10) (neg2 b58) b206 b242 b342 b477 (neg2 b376) (neg2 b33) b241 b373 b476

theorem d15739 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 63 ∨ ¬ v 19 ∨ ¬ v 2 ∨ v 375 ∨ v 508 ∨ ¬ v 21 ∨ ¬ v 3 ∨ v 8 ∨ v 20 ∨ ¬ v 10 ∨ ¬ v 382 ∨ v 507 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  exact u5x5 (d10361 v h) b26 (neg2 b329) b477 b476 b475

theorem d15740 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 19 ∨ v 508 ∨ ¬ v 21 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 207 ∨ v 62 ∨ ¬ v 10 ∨ v 583 ∨ v 507 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 241 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b490 : v 490 := u5x2 (d9957 v h) (neg2 b61) (neg2 b377) b27 b489
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b35 : ¬ v 35 := u4x1 h.g6.c534 (neg2 b33) (neg2 b49) (neg2 b51)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b34 : v 34 := u9x0 (d15692 v h) b614 b586 b612 b584 (neg2 b281) b583 b242 b241
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  exact u7x7 (d15561 v h) b27 b207 b25 b610 b582 (neg2 b275) (neg2 b61)

theorem d15741 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 275 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u7x0 (d15734 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b375 : ¬ v 375 := u12x0 (d15737 v h) b508 (neg2 b3) b414 b20 (neg2 b10) (neg2 b68) (neg2 b444) b477 b60 b138 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b63 : ¬ v 63 := u17x0 (d15738 v h) b375 b508 (neg2 b3) (neg2 b425) b207 b62 (neg2 b10) (neg2 b58) b342 (neg2 b75) b477 (neg2 b376) (neg2 b33) b241 b373 b476
  have b36 : v 36 := u24x0 (d15739 v h) b63 (neg2 b19) (neg2 b2) b375 b508 (neg2 b21) (neg2 b3) b8 b20 (neg2 b10) (neg2 b382) b507 (neg2 b379) b475 (neg2 b378) (neg2 b377) (neg2 b444) b477 b60 (neg2 b33) b241 b373 b476
  have b509 : v 509 := u21x0 (d15740 v h) (neg2 b36) (neg2 b19) b508 (neg2 b21) (neg2 b275) (neg2 b3) (neg2 b425) b207 b62 (neg2 b10) b583 b507 b475 (neg2 b377) (neg2 b61) b477 (neg2 b376) (neg2 b33) b241 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b494 : v 494 := u5x3 (d9960 v h) b62 (neg2 b379) b493 b29
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d15742 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 2 ∨ v 375 ∨ v 63 ∨ v 21 ∨ ¬ v 3 ∨ v 8 ∨ v 20 ∨ ¬ v 10 ∨ ¬ v 341 ∨ v 583 ∨ v 507 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 378 ∨ v 79 ∨ ¬ v 61 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 373 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d15743 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ v 586 ∨ v 614 ∨ ¬ v 281 ∨ v 583 ∨ ¬ v 61 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  exact u9x9 (d15692 v h) b34 b614 b586 b612 b584 (neg2 b281) b583 b242 b241

theorem d15744 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 586 ∨ v 614 ∨ v 509 ∨ ¬ v 36 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 583 ∨ v 507 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 60 ∨ ¬ v 33 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b35 : v 35 := u8x0 (d15743 v h) b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15745 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 36 ∨ ¬ v 2 ∨ v 508 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 425 ∨ v 207 ∨ v 62 ∨ ¬ v 10 ∨ v 583 ∨ v 507 ∨ ¬ v 379 ∨ v 475 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b34 : v 34 := u15x0 (d15744 v h) b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b9 : ¬ v 9 := u11x2 (d15707 v h) (neg2 b49) b62 (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b26 : v 26 := u5x3 (d9952 v h) b62 (neg2 b376) b485 b486
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b27 : v 27 := u7x0 (d15561 v h) b207 b25 b610 b582 (neg2 b275) (neg2 b61)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d15746 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u7x0 (d15734 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b21 : ¬ v 21 := u10x0 (d15741 v h) (neg2 b275) (neg2 b3) b8 (neg2 b10) b477 b60 b18 b69 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b375 : ¬ v 375 := u12x0 (d15737 v h) b508 (neg2 b3) b414 b20 (neg2 b10) (neg2 b68) (neg2 b444) b477 b60 b138 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b36 : v 36 := u22x0 (d15742 v h) (neg2 b2) b375 b63 b21 (neg2 b3) b8 b20 (neg2 b10) (neg2 b341) b583 b507 (neg2 b379) b475 (neg2 b378) b79 (neg2 b61) b60 (neg2 b33) b241 b373 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b509 : v 509 := u22x0 (d15745 v h) (neg2 b36) (neg2 b2) b508 (neg2 b275) (neg2 b3) (neg2 b425) b207 b62 (neg2 b10) b583 b507 (neg2 b379) b475 (neg2 b377) (neg2 b61) b477 b60 (neg2 b33) b241 b59 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b172 : v 172 := u6x2 (d10515 v h) b69 b70 b173 (neg2 b444) (neg2 b374)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b303 : v 303 := u7x5 (d10040 v h) b21 (neg2 b86) (neg2 b299) b301 b300 b304
  exact u3x3 h.g17.c1503 (neg2 b303) (neg2 b94) b29

theorem d15747 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 8 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b20 : ¬ v 20 := u7x0 (d15734 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : ¬ v 275 := u9x0 (d15746 v h) (neg2 b3) b8 (neg2 b10) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b508 : v 508 := u12x1 (d15737 v h) (neg2 b375) (neg2 b3) b414 b20 (neg2 b10) (neg2 b68) (neg2 b444) b477 b60 b138 b476
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d15748 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u7x0 (d15734 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b3 : ¬ v 3 := u8x0 (d15747 v h) b8 (neg2 b10) b477 b60 b18 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  exact u4x4 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d15749 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 275 ∨ v 36 ∨ v 37 ∨ ¬ v 3 ∨ v 578 ∨ v 550 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b508 : v 508 := u8x1 (d15694 v h) b36 (neg2 b63) b37 (neg2 b341) b583 b507 (neg2 b75)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  exact u7x7 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)

theorem d15750 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 299 ∨ v 614 ∨ v 586 ∨ v 37 ∨ v 583 ∨ ¬ v 444 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b38 : v 38 := u9x1 (d15712 v h) (neg2 b64) b614 b586 (neg2 b299) b37 b583 b242 b241
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d15751 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 86 ∨ v 36 ∨ v 37 ∨ ¬ v 3 ∨ v 578 ∨ v 550 ∨ ¬ v 10 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 547 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : ¬ v 63 := u11x0 (d15749 v h) (neg2 b275) b36 b37 (neg2 b3) b578 b550 (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b548 : ¬ v 548 := u8x0 (d15750 v h) (neg2 b299) b614 b586 b37 b583 (neg2 b444) b241
  have b17 : v 17 := u5x1 (d10477 v h) (neg2 b275) (neg2 b86) b548 b550
  have b21 : v 21 := u6x0 (d10150 v h) (neg2 b299) (neg2 b86) b548 b547 b550
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15752 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ v 20 ∨ ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 547 ∨ ¬ v 33 ∨ v 241 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b275 : ¬ v 275 := u13x0 (d15751 v h) (neg2 b86) b36 b37 (neg2 b3) b578 b550 (neg2 b10) (neg2 b341) (neg2 b68) (neg2 b444) b547 b241
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b343 : v 343 := u7x3 (d10087 v h) b20 (neg2 b86) b342 (neg2 b341) b345 b346
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  exact u2x2 h.g20.c1811 (neg2 b343) b83

theorem d15753 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 194 ∨ v 189 ∨ v 86 ∨ v 3 ∨ ¬ v 8 ∨ v 207 ∨ ¬ v 10 ∨ v 475 ∨ v 79 ∨ ¬ v 61 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b544 : v 544 := u11x1 (d15560 v h) b3 (neg2 b29) (neg2 b275) (neg2 b61) b477 b475 b60 (neg2 b10) b18 b476
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b25 : v 25 := u7x2 (d15561 v h) b27 b207 b610 b582 (neg2 b275) (neg2 b61)
  exact u10x10 (d12050 v h) b86 b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189

theorem d15754 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b20 : ¬ v 20 := u7x0 (d15734 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b8 : v 8 := u7x0 (d15748 v h) (neg2 b10) b477 b60 b18 b69 b476
  have b3 : ¬ v 3 := u12x0 (d15752 v h) (neg2 b8) b20 (neg2 b10) (neg2 b68) (neg2 b444) b477 b547 (neg2 b33) b241 b59 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b275 : ¬ v 275 := u18x0 (d15753 v h) (neg2 b29) (neg2 b36) b194 b189 b86 b3 (neg2 b8) b207 (neg2 b10) b475 b79 (neg2 b61) b477 b60 (neg2 b33) b18 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d15755 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 3 ∨ v 525 ∨ v 509 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 341 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b63 : v 63 := u5x0 (d9984 v h) (neg2 b378) b36 b526 b525
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d15756 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 275 ∨ v 277 ∨ v 17 ∨ v 509 ∨ ¬ v 44 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u11x0 (d15697 v h) b277 b588 b560 b616 b45 (neg2 b275) b587 b559 b615 b276
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  exact u7x7 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)

theorem d15758 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 36 ∨ v 529 ∨ ¬ v 20 ∨ ¬ v 380 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b54 : ¬ v 54 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51)
  have b530 : v 530 := u5x4 (d9989 v h) (neg2 b64) (neg2 b380) b38 b529
  exact u2x2 h.g30.c2629 (neg2 b530) b54

theorem d15759 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 578 ∨ v 550 ∨ v 63 ∨ ¬ v 275 ∨ v 17 ∨ ¬ v 36 ∨ v 299 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b64 : ¬ v 64 := u8x0 (d15758 v h) (neg2 b51) (neg2 b19) (neg2 b36) b529 (neg2 b20) (neg2 b380) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b576 : v 576 := u7x4 (d15522 v h) b17 b550 b578 (neg2 b275) b548 (neg2 b68)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d15760 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 277 ∨ v 17 ∨ ¬ v 36 ∨ v 299 ∨ ¬ v 44 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u12x0 (d15756 v h) (neg2 b275) b277 b17 b509 (neg2 b44) (neg2 b20) b10 (neg2 b68) (neg2 b444) b60 b18
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b19 : ¬ v 19 := u11x0 (d15759 v h) b578 b550 b63 (neg2 b275) b17 (neg2 b36) b299 (neg2 b20) (neg2 b68) (neg2 b444)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d15761 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 414 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b275 : ¬ v 275 := u12x0 (d15760 v h) b277 b17 (neg2 b36) b299 (neg2 b44) (neg2 b20) b10 (neg2 b68) (neg2 b444) b60 b18
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d15762 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b36 : ¬ v 36 := u11x0 (d15761 v h) (neg2 b281) (neg2 b44) b414 (neg2 b20) b10 (neg2 b68) (neg2 b444) b60 (neg2 b33) b18
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b508 : v 508 := u5x3 (d10124 v h) b36 (neg2 b341) b509 b507
  have b3 : ¬ v 3 := u16x1 (d15755 v h) b36 b525 b509 (neg2 b281) (neg2 b44) (neg2 b20) b10 (neg2 b341) b507 (neg2 b379) (neg2 b378) (neg2 b444) b60 (neg2 b33) b18
  have b375 : ¬ v 375 := u10x2 (d15519 v h) (neg2 b413) b614 b477 (neg2 b444) b60 (neg2 b68) (neg2 b508) b18 b476
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d15763 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 281 ∨ ¬ v 63 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b509 : v 509 := u12x4 (d15756 v h) (neg2 b63) (neg2 b275) b277 b17 (neg2 b44) (neg2 b20) b10 (neg2 b68) (neg2 b444) b60 b18
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2112 (neg2 b398) b323

theorem d15764 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 7 ∨ ¬ v 281 ∨ v 544 ∨ v 614 ∨ v 586 ∨ ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b34 : v 34 := u9x0 (d15692 v h) b614 b586 b612 b584 (neg2 b281) b583 b242 b241
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u13x0 (d15337 v h) b414 b6 b576 b544 (neg2 b508) b206 (neg2 b68) (neg2 b73) b60 b4 b18 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b16 : v 16 := u3x2 h.g24.c2189 (neg2 b413) (neg2 b317)
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d15765 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 63 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b44 : ¬ v 44 := u15x0 (d15763 v h) (neg2 b281) (neg2 b63) (neg2 b275) (neg2 b3) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b59 b18 b476
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b508 : ¬ v 508 := u14x0 (d15764 v h) (neg2 b7) (neg2 b281) b544 b614 b586 (neg2 b3) (neg2 b8) (neg2 b68) (neg2 b444) b60 (neg2 b33) b18 b476
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d15766 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ v 425 ∨ v 421 ∨ ¬ v 21 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 60 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b6 : ¬ v 6 := u12x6 (d15362 v h) (neg2 b53) (neg2 b20) b550 b578 b425 (neg2 b374) (neg2 b21) b60 (neg2 b444) b70 b69
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d15767 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 275 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b281 : ¬ v 281 := u14x0 (d15765 v h) (neg2 b63) (neg2 b275) (neg2 b3) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b59 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u13x0 (d15766 v h) b550 b578 (neg2 b53) b425 b421 (neg2 b21) b17 (neg2 b20) (neg2 b444) b60 b70 b69
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b29 : ¬ v 29 := u4x1 h.g5.c424 (neg2 b25) (neg2 b33) (neg2 b37)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u7x7 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b207 b206

theorem d15768 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 26 ∨ v 550 ∨ v 578 ∨ v 386 ∨ v 522 ∨ ¬ v 44 ∨ ¬ v 509 ∨ v 63 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 477 ∨ ¬ v 376 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b43 : v 43 := u8x0 (d15644 v h) b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  exact u4x4 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d15769 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 421 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ v 41 ∨ ¬ v 299 ∨ ¬ v 44 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 60 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b19 : v 19 := u8x0 (d11293 v h) b17 (neg2 b374) b69 b550 b578 (neg2 b444) b70
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b5 : ¬ v 5 := u4x0 h.g1.c155 (neg2 b9) (neg2 b51) (neg2 b53)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b96 : ¬ v 96 := u4x2 (d10466 v h) b41 (neg2 b323) b588
  have b103 : ¬ v 103 := u4x2 (d10468 v h) b41 (neg2 b323) b616
  have b89 : ¬ v 89 := u4x2 (d10464 v h) b41 (neg2 b323) b560
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d15770 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b41 : ¬ v 41 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b44)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b281 : ¬ v 281 := u17x0 (d15768 v h) (neg2 b26) b550 b578 b386 b522 (neg2 b44) (neg2 b509) b63 b17 (neg2 b20) (neg2 b444) b477 (neg2 b376) b18 b69 b476
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b375 : v 375 := u15x0 (d15769 v h) b421 b550 b578 (neg2 b53) b41 (neg2 b299) (neg2 b44) b17 (neg2 b8) (neg2 b20) (neg2 b444) b60 b70 b69
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b7 : v 7 := u3x2 h.g23.c2067 (neg2 b375) (neg2 b341)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d15771 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 576 ∨ v 548 ∨ v 578 ∨ v 550 ∨ ¬ v 68 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b93 : ¬ v 93 := u6x5 (d10200 v h) (neg2 b281) b18 b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15772 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 51 ∨ v 4 ∨ ¬ v 55 ∨ ¬ v 414 ∨ v 548 ∨ v 582 ∨ ¬ v 53 ∨ ¬ v 25 ∨ ¬ v 21 ∨ v 586 ∨ v 10 ∨ ¬ v 444 ∨ v 477 ∨ v 547 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b6 : ¬ v 6 := u9x1 (d15345 v h) (neg2 b414) b477 (neg2 b508) (neg2 b444) b10 b18 b69 b476
  have b173 : v 173 := u26x0 (d15329 v h) (neg2 b55) b548 (neg2 b53) (neg2 b51) b582 b586 (neg2 b26) (neg2 b329) b6 (neg2 b21) (neg2 b35) (neg2 b508) b591 b579 b475 b547 b206 b242 b241 b330 (neg2 b74) b4 b583 b18 b476
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15773 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b63 : v 63 := u8x0 (d15770 v h) (neg2 b3) (neg2 b20) b477 b60 b18 b69 b476
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b275 : ¬ v 275 := u9x1 (d15767 v h) (neg2 b63) (neg2 b3) (neg2 b20) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b19 : ¬ v 19 := u8x0 (d15722 v h) (neg2 b53) (neg2 b21) (neg2 b7) b389 (neg2 b20) (neg2 b377) b59
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b281 : ¬ v 281 := u8x0 (d15771 v h) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b4 : ¬ v 4 := u5x1 (d15490 v h) (neg2 b375) (neg2 b8) (neg2 b329) (neg2 b341)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b508 : ¬ v 508 := u18x0 (d15772 v h) (neg2 b51) b4 (neg2 b55) (neg2 b414) b548 b582 (neg2 b53) (neg2 b25) (neg2 b21) b586 b10 (neg2 b444) b477 b547 b18 b69 b476
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b29 : ¬ v 29 := u4x1 h.g5.c424 (neg2 b25) (neg2 b33) (neg2 b37)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u7x7 (d10375 v h) b477 b476 b475 (neg2 b509) b208 b207 b206

theorem d15774 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 544 ∨ v 12 ∨ ¬ v 85 ∨ v 3 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d15775 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 12 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b275 : ¬ v 275 := u7x0 (d15774 v h) b544 b12 (neg2 b85) b3 b411 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d15776 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 281 ∨ ¬ v 173 ∨ ¬ v 85 ∨ v 78 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 10 ∨ v 526 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d15777 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 36 ∨ v 148 ∨ v 207 ∨ ¬ v 85 ∨ v 78 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 60 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b352 : ¬ v 352 := u3x0 h.g21.c1880 (neg2 b99) b10
  have b304 : ¬ v 304 := u3x0 h.g17.c1508 (neg2 b99) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b508 : ¬ v 508 := u5x3 (d10494 v h) b476 b475 (neg2 b243) (neg2 b208)
  exact u9x9 (d14881 v h) (neg2 b63) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)

theorem d15778 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 281 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b3 : ¬ v 3 := u7x0 (d15773 v h) (neg2 b20) b477 b60 b18 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b36 : v 36 := u14x0 (d15776 v h) (neg2 b281) (neg2 b173) (neg2 b85) b78 b3 (neg2 b8) (neg2 b20) b10 b526 (neg2 b58) (neg2 b61) b60 b18
  have b63 : ¬ v 63 := u15x0 (d15777 v h) (neg2 b36) b148 b207 (neg2 b85) b78 b3 (neg2 b8) (neg2 b20) b10 (neg2 b58) (neg2 b444) b60 b18 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b44 : ¬ v 44 := u17x6 (d15768 v h) (neg2 b281) (neg2 b26) b550 b578 b386 b522 (neg2 b509) b63 b17 (neg2 b20) (neg2 b444) b477 (neg2 b376) b18 b69 b476
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d15779 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u7x0 (d15773 v h) (neg2 b20) b477 b60 b18 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b36 : v 36 := u14x0 (d15776 v h) (neg2 b281) (neg2 b173) (neg2 b85) b78 b3 (neg2 b8) (neg2 b20) b10 b526 (neg2 b58) (neg2 b61) b60 b18
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b275 : ¬ v 275 := u8x0 (d15778 v h) (neg2 b281) (neg2 b20) b477 b60 b18 b69 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b328 : v 328 := u7x2 (d10068 v h) b3 (neg2 b85) b325 b324 b327 (neg2 b323)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d15780 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ v 425 ∨ v 421 ∨ v 417 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 60 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u13x7 (d15766 v h) (neg2 b374) b550 b578 (neg2 b53) b425 b421 (neg2 b21) (neg2 b20) (neg2 b444) b60 b70 b69
  exact u7x7 (d15662 v h) (neg2 b17) (neg2 b20) (neg2 b21) (neg2 b53) b417 (neg2 b8) b60

theorem d15781 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b8 : v 8 := u10x0 (d15762 v h) (neg2 b20) b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b18 b476
  have b3 : ¬ v 3 := u7x0 (d15773 v h) (neg2 b20) b477 b60 b18 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u7x0 (d15779 v h) (neg2 b20) b477 b60 b18 b69 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b37 : ¬ v 37 := u4x1 h.g6.c536 (neg2 b33) (neg2 b49) (neg2 b53)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : ¬ v 21 := u14x0 (d15780 v h) (neg2 b374) b550 b578 (neg2 b53) b425 b421 b417 (neg2 b8) (neg2 b20) (neg2 b444) b60 b70 b69
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b17 : v 17 := u13x0 (d15731 v h) b184 (neg2 b93) b182 (neg2 b374) b550 b578 (neg2 b275) (neg2 b8) (neg2 b20) (neg2 b444) b70 b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b576 : v 576 := u6x2 (d10206 v h) b21 (neg2 b299) b578 b575 (neg2 b93)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d15782 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 281 ∨ v 578 ∨ v 550 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  exact u8x8 (d15771 v h) (neg2 b281) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18

theorem d15783 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 275 ∨ v 610 ∨ v 582 ∨ ¬ v 34 ∨ ¬ v 281 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 61 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b608 : ¬ v 608 := u3x0 h.g38.c3398 (neg2 b61) b27
  have b25 : v 25 := u7x2 (d15561 v h) b27 b207 b610 b582 (neg2 b275) (neg2 b61)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b101 : ¬ v 101 := u6x4 (d10269 v h) (neg2 b281) b26 b610 b608 b607
  have b94 : ¬ v 94 := u6x4 (d10213 v h) (neg2 b281) b26 b582 b579 b580
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d15784 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 281 ∨ v 578 ∨ v 550 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u8x8 (d15771 v h) (neg2 b281) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18

theorem d15785 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 19 ∨ v 610 ∨ v 582 ∨ v 4 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 508 ∨ ¬ v 281 ∨ v 414 ∨ v 8 ∨ v 207 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 60 ∨ ¬ v 33 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b85 : ¬ v 85 := u12x10 (d14491 v h) b4 b508 (neg2 b63) b10 b411 b476 b544 b507 b8 b475 b60
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b275 : ¬ v 275 := u11x1 (d15783 v h) b27 b610 b582 (neg2 b34) (neg2 b281) b207 b607 b579 (neg2 b61) (neg2 b33)
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d15786 (v : Nat → Prop) (h : Inputs v) : v 390 ∨ ¬ v 2 ∨ v 43 ∨ ¬ v 27 ∨ v 63 ∨ ¬ v 34 ∨ v 485 ∨ v 62 ∨ ¬ v 377 ∨ ¬ v 376 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b390 : ¬ v 390 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b522 : v 522 := u8x3 (d15644 v h) b43 b63 (neg2 b34) b390 (neg2 b2) (neg2 b377) b59
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  exact u2x2 h.g28.c2470 (neg2 b486) b50

theorem d15787 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 560 ∨ v 616 ∨ v 588 ∨ ¬ v 275 ∨ v 277 ∨ v 41 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inl z))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b96 : ¬ v 96 := u4x2 (d10466 v h) b41 (neg2 b323) b588
  have b103 : ¬ v 103 := u4x2 (d10468 v h) b41 (neg2 b323) b616
  have b89 : ¬ v 89 := u4x2 (d10464 v h) b41 (neg2 b323) b560
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 (d10007 v h) b89 b280 b277 b276 b279 (neg2 b275)

theorem d15788 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 63 ∨ v 610 ∨ v 582 ∨ v 277 ∨ ¬ v 45 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 281 ∨ v 207 ∨ v 62 ∨ v 607 ∨ v 579 ∨ ¬ v 377 ∨ ¬ v 61 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b27 : v 27 := u11x0 (d15783 v h) (neg2 b275) b610 b582 (neg2 b34) (neg2 b281) b207 b607 b579 (neg2 b61) (neg2 b33)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b323 : ¬ v 323 := u8x0 (d15787 v h) b560 b616 b588 (neg2 b275) b277 b41 b276
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u11x11 (d15786 v h) b390 (neg2 b2) b43 (neg2 b27) b63 (neg2 b34) b485 b62 (neg2 b377) (neg2 b376) b59

theorem d15789 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 3 ∨ v 207 ∨ v 578 ∨ v 550 ∨ v 62 ∨ v 10 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : ¬ v 508 := u8x0 (d15782 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u5x0 (d10124 v h) (neg2 b341) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b34 : v 34 := u15x0 (d15744 v h) b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b28 : ¬ v 28 := u4x0 h.g5.c467 (neg2 b29) (neg2 b44) (neg2 b45)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b63 : ¬ v 63 := u19x0 (d15785 v h) (neg2 b19) b610 b582 b4 (neg2 b34) (neg2 b29) b508 (neg2 b281) b414 b8 b207 b10 (neg2 b68) (neg2 b444) b60 (neg2 b33) b138 b476
  have b275 : ¬ v 275 := u19x0 (d15788 v h) b63 b610 b582 b277 (neg2 b45) (neg2 b34) b41 (neg2 b29) (neg2 b281) b207 b62 b607 b579 (neg2 b377) (neg2 b61) (neg2 b376) (neg2 b33) b59
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d15790 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 63 ∨ ¬ v 86 ∨ v 194 ∨ v 193 ∨ v 36 ∨ v 578 ∨ v 550 ∨ ¬ v 341 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b508 : ¬ v 508 := u8x0 (d15782 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b548 : v 548 := u6x3 (d10147 v h) (neg2 b281) b18 (neg2 b86) b547 b550
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b35 : ¬ v 35 := u4x2 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b37)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : ¬ v 38 := u4x3 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37)
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d15791 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 281 ∨ ¬ v 3 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u6x0 (d15781 v h) b477 b60 b18 b69 b476
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b8 : v 8 := u15x0 (d15789 v h) (neg2 b3) b207 b578 b550 b62 b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b59 b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b6 : ¬ v 6 := u9x1 (d15345 v h) (neg2 b414) b477 (neg2 b508) (neg2 b444) b10 b18 b69 b476
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b434 : v 434 := u5x3 (d9916 v h) b60 (neg2 b380) b12 b433
  exact u2x2 h.g25.c2251 (neg2 b434) b54

theorem d15792 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 3 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u6x0 (d15781 v h) b477 b60 b18 b69 b476
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b8 : v 8 := u15x0 (d15789 v h) (neg2 b3) b207 b578 b550 b62 b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b59 b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b281 : ¬ v 281 := u13x0 (d15790 v h) (neg2 b63) (neg2 b86) b194 b193 b36 b578 b550 (neg2 b341) (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b508 : ¬ v 508 := u8x0 (d15791 v h) b281 (neg2 b3) b477 b60 b18 b69 b476
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b37 : v 37 := u8x3 (d15694 v h) b36 b508 (neg2 b63) (neg2 b341) b583 b507 (neg2 b75)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b49 : ¬ v 49 := u4x2 h.g6.c536 (neg2 b33) (neg2 b37) (neg2 b53)
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b345 : v 345 := u7x5 (d10087 v h) b20 (neg2 b86) b342 b343 (neg2 b341) b346
  have b28 : v 28 := u3x2 h.g20.c1830 (neg2 b345) (neg2 b94)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25) (neg2 b28)

theorem d15793 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 26 ∨ ¬ v 53 ∨ v 481 ∨ ¬ v 299 ∨ ¬ v 509 ∨ ¬ v 86 ∨ v 614 ∨ v 586 ∨ v 550 ∨ v 62 ∨ v 583 ∨ ¬ v 444 ∨ v 547 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b548 : v 548 := u6x3 (d10147 v h) (neg2 b281) b18 (neg2 b86) b547 b550
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b37 : v 37 := u8x4 (d15750 v h) (neg2 b548) (neg2 b299) b614 b586 b583 (neg2 b444) b241
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b49 : ¬ v 49 := u4x2 h.g6.c536 (neg2 b33) (neg2 b37) (neg2 b53)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  exact u2x2 h.g28.c2459 (neg2 b482) b49

theorem d15794 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 275 ∨ ¬ v 299 ∨ ¬ v 509 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 183 ∨ v 614 ∨ v 586 ∨ ¬ v 3 ∨ v 606 ∨ v 550 ∨ v 583 ∨ ¬ v 61 ∨ v 603 ∨ v 547 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b21 : v 21 := u6x0 (d10150 v h) (neg2 b299) (neg2 b86) b548 b547 b550
  have b17 : v 17 := u5x1 (d10477 v h) (neg2 b275) (neg2 b86) b548 b550
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b100 : ¬ v 100 := u6x2 (d10259 v h) b22 (neg2 b305) b604 b603 b606
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  exact u2x2 h.g11.c943 (neg2 b184) b100

theorem d15795 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 421 ∨ v 5 ∨ ¬ v 44 ∨ ¬ v 8 ∨ ¬ v 377 ∨ v 60 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43) (neg2 b44)

theorem d15796 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 51 ∨ ¬ v 26 ∨ v 5 ∨ ¬ v 53 ∨ v 497 ∨ ¬ v 299 ∨ ¬ v 2 ∨ ¬ v 86 ∨ v 178 ∨ v 243 ∨ v 550 ∨ ¬ v 380 ∨ ¬ v 444 ∨ v 547 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b54 : ¬ v 54 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  exact u5x5 (d9965 v h) (neg2 b64) (neg2 b380) b30 b497 b498

theorem d15797 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b20 : ¬ v 20 := u6x0 (d15781 v h) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b606 : ¬ v 606 := u3x0 h.g38.c3374 (neg2 b341) b20
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b8 : v 8 := u15x0 (d15789 v h) (neg2 b3) b207 b578 b550 b62 b10 (neg2 b68) (neg2 b444) b477 b60 (neg2 b33) b59 b18 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b63 : ¬ v 63 := u7x0 (d15792 v h) (neg2 b3) b477 b60 b18 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b293 : ¬ v 293 := u2x1 h.g30.c2614 (neg2 b525)
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b497 : ¬ v 497 := u2x0 h.g28.c2498 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b281 : ¬ v 281 := u16x0 (d15793 v h) (neg2 b26) (neg2 b53) b481 (neg2 b299) (neg2 b509) (neg2 b86) b614 b586 b550 b62 b583 (neg2 b444) b547 (neg2 b33) b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b51 : v 51 := u8x0 (d15795 v h) b421 b5 (neg2 b44) (neg2 b8) (neg2 b377) b60 b59
  have b19 : ¬ v 19 := u16x0 (d15796 v h) (neg2 b51) (neg2 b26) b5 (neg2 b53) b497 (neg2 b299) (neg2 b2) (neg2 b86) b178 b243 b550 (neg2 b380) (neg2 b444) b547 b241
  have b275 : ¬ v 275 := u17x1 (d15794 v h) b19 (neg2 b299) (neg2 b509) (neg2 b78) (neg2 b86) b183 b614 b586 (neg2 b3) b606 b550 b583 (neg2 b61) b603 b547 (neg2 b33)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d15798 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u6x0 (d15687 v h) b477 b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u6x0 (d15754 v h) b477 b60 b18 b69 b476
  have b20 : ¬ v 20 := u6x0 (d15781 v h) b477 b60 b18 b69 b476
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b3 : ¬ v 3 := u6x0 (d15797 v h) b477 b60 b18 b69 b476
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : ¬ v 41 := u4x2 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b45)
  exact u2x2 h.g25.c2204 (neg2 b417) b41

theorem d15799 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 37 ∨ ¬ v 63 ∨ ¬ v 329 ∨ v 583 ∨ v 36 ∨ ¬ v 293 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  exact u8x8 (d15526 v h) b36 b584 b614 b586 (neg2 b293) b612 (neg2 b63) b583

theorem d15800 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 10 ∨ ¬ v 63 ∨ v 421 ∨ ¬ v 287 ∨ v 550 ∨ v 578 ∨ ¬ v 52 ∨ ¬ v 377 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 547 ∨ v 575 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d15801 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 17 ∨ ¬ v 34 ∨ v 450 ∨ v 454 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  exact u4x4 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d15802 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 63 ∨ v 421 ∨ ¬ v 445 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 58 ∨ v 36 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b275 : ¬ v 275 := u10x0 (d15504 v h) (neg2 b3) (neg2 b445) b550 b578 (neg2 b477) b547 b575 (neg2 b63) (neg2 b10)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b34 : v 34 := u7x0 (d15799 v h) b37 (neg2 b63) (neg2 b329) b583 b36 (neg2 b293)
  have b17 : ¬ v 17 := u14x0 (d15800 v h) (neg2 b10) (neg2 b63) b421 (neg2 b287) b550 b578 (neg2 b52) (neg2 b377) (neg2 b3) (neg2 b20) b547 b575 b60
  have b61 : v 61 := u8x0 (d15801 v h) b17 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33) b18
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b35 : v 35 := u5x2 (d9981 v h) (neg2 b61) (neg2 b377) b522 b521
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d15803 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 414 ∨ ¬ v 68 ∨ v 36 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b10 : ¬ v 10 := u15x0 (d15802 v h) (neg2 b63) b421 (neg2 b445) (neg2 b329) (neg2 b52) (neg2 b58) b36 (neg2 b3) (neg2 b20) (neg2 b477) b60 (neg2 b33) b59 b18
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b4 : ¬ v 4 := u9x4 (d15452 v h) (neg2 b508) (neg2 b477) (neg2 b58) b444 b10 b18 b69 b476
  have b51 : ¬ v 51 := u11x3 (d15253 v h) (neg2 b52) (neg2 b20) (neg2 b53) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b29 : ¬ v 29 := u12x2 (d15299 v h) (neg2 b445) (neg2 b477) (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b58) (neg2 b6) b10 b18 b69
  exact u13x13 (d15293 v h) b29 (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476

theorem d15804 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 51 ∨ v 389 ∨ ¬ v 52 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 393 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d15805 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 51 ∨ ¬ v 287 ∨ ¬ v 52 ∨ ¬ v 293 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d15806 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 42 ∨ v 61 ∨ ¬ v 10 ∨ ¬ v 347 ∨ v 63 ∨ ¬ v 445 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 477 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b374 : ¬ v 374 := u5x0 (d15805 v h) (neg2 b51) (neg2 b287) (neg2 b52) (neg2 b293)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  exact u4x4 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42) (neg2 b45)

theorem d15807 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 10 ∨ ¬ v 347 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 445 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b275 : ¬ v 275 := u13x0 (d15806 v h) (neg2 b42) b61 (neg2 b10) (neg2 b347) b63 (neg2 b445) (neg2 b329) (neg2 b52) (neg2 b58) (neg2 b3) (neg2 b477) (neg2 b33)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b17 : v 17 := u8x1 (d15801 v h) b61 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33) b18
  have b21 : v 21 := u5x2 (d9936 v h) b61 (neg2 b379) b461 b462
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15808 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 36 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b63 : ¬ v 63 := u13x0 (d15803 v h) (neg2 b329) (neg2 b52) (neg2 b414) (neg2 b68) b36 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b61 : v 61 := u15x0 (d15807 v h) (neg2 b10) (neg2 b347) (neg2 b34) b63 (neg2 b445) (neg2 b329) (neg2 b52) (neg2 b58) (neg2 b3) (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d15809 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b68 : ¬ v 68 := u10x0 (d15808 v h) b36 b8 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b66 : ¬ v 66 := u4x0 (d10404 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b93 : ¬ v 93 := u8x1 (d15455 v h) (neg2 b329) b576 (neg2 b477) b443 b575 b444 b18
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10220 v h) b36 (neg2 b293) b586 b584 b583
  have b172 : v 172 := u4x0 (d10335 v h) b173 (neg2 b414) (neg2 b445)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15810 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 287 ∨ v 450 ∨ v 281 ∨ v 494 ∨ ¬ v 329 ∨ v 583 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b29 : v 29 := u5x4 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b35 : ¬ v 35 := u8x2 (d14895 v h) b281 (neg2 b377) (neg2 b378) b6 (neg2 b36) b8 b60
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15811 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 287 ∨ v 550 ∨ v 578 ∨ ¬ v 52 ∨ ¬ v 377 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 547 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  exact u2x2 h.g30.c2607 (neg2 b522) b51

theorem d15812 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b36 : v 36 := u9x0 (d15809 v h) b8 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b61 : ¬ v 61 := u10x0 (d15811 v h) (neg2 b287) b550 b578 (neg2 b52) (neg2 b377) (neg2 b36) (neg2 b20) b547 b575
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b10 : ¬ v 10 := u20x1 (d15810 v h) b61 (neg2 b27) (neg2 b287) b450 b281 b494 (neg2 b329) b583 (neg2 b379) (neg2 b378) (neg2 b377) (neg2 b63) b17 (neg2 b36) b8 (neg2 b3) b60 (neg2 b33) b18
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b51 : ¬ v 51 := u11x3 (d15253 v h) (neg2 b52) (neg2 b20) (neg2 b53) (neg2 b287) b550 b578 (neg2 b63) (neg2 b75) b547 b575
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b29 : ¬ v 29 := u12x2 (d15299 v h) (neg2 b445) (neg2 b477) (neg2 b5) b60 (neg2 b63) (neg2 b75) (neg2 b58) (neg2 b6) b10 b18 b69
  exact u13x13 (d15293 v h) b29 (neg2 b5) b60 (neg2 b508) (neg2 b75) (neg2 b68) (neg2 b6) b444 b4 b10 b59 b18 b476

theorem d15813 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 508 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 425 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b61 : ¬ v 61 := u10x0 (d15811 v h) (neg2 b287) b550 b578 (neg2 b52) (neg2 b377) (neg2 b36) (neg2 b20) b547 b575
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d15814 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b36 : v 36 := u9x0 (d15809 v h) b8 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b63 : ¬ v 63 := u9x0 (d15812 v h) b8 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : ¬ v 58 := u11x0 (d15813 v h) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b425 b60 (neg2 b33) b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b93 : ¬ v 93 := u8x1 (d15455 v h) (neg2 b329) b576 (neg2 b477) b443 b575 b444 b18
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b172 : v 172 := u4x0 (d10335 v h) b173 (neg2 b414) (neg2 b445)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b19 : v 19 := u6x0 (d10148 v h) (neg2 b287) (neg2 b86) b548 b547 b550
  exact u4x4 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d15815 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 61 ∨ ¬ v 58 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b450 : v 450 := u6x2 (d15671 v h) (neg2 b275) (neg2 b413) (neg2 b20) (neg2 b8) b61
  have b49 : ¬ v 49 := u4x2 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b50)
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d15816 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 548 ∨ v 576 ∨ v 37 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 36 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b413 : ¬ v 413 := u10x0 (d15815 v h) b61 (neg2 b58) b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) (neg2 b376) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b34 : v 34 := u7x0 (d15799 v h) b37 (neg2 b63) (neg2 b329) b583 b36 (neg2 b293)
  have b275 : ¬ v 275 := u7x3 (d15522 v h) b17 b550 b578 b576 b548 (neg2 b68)
  have b450 : v 450 := u8x3 (d15801 v h) b61 b17 (neg2 b34) b454 (neg2 b376) (neg2 b33) b18
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b323 : ¬ v 323 := u2x1 h.g26.c2332 (neg2 b450)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d15817 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 61 ∨ ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 509 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b19 : v 19 := u7x1 (d15645 v h) (neg2 b61) (neg2 b335) (neg2 b281) (neg2 b68) b444 b18
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b173 : ¬ v 173 := u7x0 (d15449 v h) b445 (neg2 b508) (neg2 b477) b443 b444 b476
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : ¬ v 45 := u16x1 (d15355 v h) b173 (neg2 b43) b311 (neg2 b7) (neg2 b2) (neg2 b8) (neg2 b281) (neg2 b293) b6 b548 (neg2 b63) b547 (neg2 b58) (neg2 b61) b18
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d15818 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b61 : v 61 := u15x0 (d15816 v h) b548 b576 b37 (neg2 b68) (neg2 b63) b36 b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b18
  have b329 : v 329 := u15x0 (d15817 v h) (neg2 b61) (neg2 b10) (neg2 b68) (neg2 b63) b509 b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) b60 b59 b18 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b93 : ¬ v 93 := u8x1 (d15455 v h) (neg2 b329) b576 (neg2 b477) b443 b575 b444 b18
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b19 : v 19 := u9x5 (d10629 v h) (neg2 b287) b576 b575 b550 b578 (neg2 b75) b548 b547
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d15819 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b8 : v 8 := u8x0 (d15814 v h) (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b10 : ¬ v 10 := u13x0 (d15818 v h) (neg2 b68) (neg2 b63) (neg2 b8) (neg2 b3) (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b413 : ¬ v 413 := u10x0 (d15815 v h) b61 (neg2 b58) b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) (neg2 b376) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b52 : ¬ v 52 := u13x2 (d15803 v h) (neg2 b63) (neg2 b329) (neg2 b414) (neg2 b68) b36 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b37 : v 37 := u7x1 (d15799 v h) b34 (neg2 b63) (neg2 b329) b583 b36 (neg2 b293)
  have b39 : ¬ v 39 := u4x1 h.g6.c556 (neg2 b37) (neg2 b53) (neg2 b55)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b612 : v 612 := u8x5 (d15526 v h) b36 b584 b614 b586 (neg2 b293) (neg2 b63) b583
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b56 : ¬ v 56 := u4x0 (d9472 v h) (neg2 b508) (neg2 b53) (neg2 b612)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b442 : ¬ v 442 := u2x0 h.g26.c2273 b56
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  exact u5x5 (d9924 v h) b60 (neg2 b382) b442 b16 b441

theorem d15820 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 61 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 74 ∨ v 17 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b35 : v 35 := u5x2 (d9981 v h) (neg2 b61) (neg2 b377) b522 b521
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b207 : ¬ v 207 := u3x0 (d9049 v h) b27 (neg2 b74)
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d15821 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b8 : v 8 := u8x0 (d15814 v h) (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b10 : ¬ v 10 := u13x0 (d15818 v h) (neg2 b68) (neg2 b63) (neg2 b8) (neg2 b3) (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b61 : v 61 := u9x0 (d15819 v h) (neg2 b63) (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b413 : ¬ v 413 := u12x0 (d15820 v h) (neg2 b61) b10 (neg2 b58) (neg2 b74) b17 b444 (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b52 : ¬ v 52 := u13x2 (d15803 v h) (neg2 b63) (neg2 b329) (neg2 b414) (neg2 b68) b36 (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b4 : ¬ v 4 := u9x4 (d15452 v h) (neg2 b508) (neg2 b477) (neg2 b58) b444 b10 b18 b69 b476
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b29 : ¬ v 29 := u8x1 (d15215 v h) (neg2 b27) b60 (neg2 b58) b6 b444 b10 b18
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b85 : ¬ v 85 := u6x3 (d11552 v h) b6 b546 b543 (neg2 b61) (neg2 b287)
  have b136 : ¬ v 136 := u15x4 (d15255 v h) (neg2 b375) (neg2 b27) b29 b5 b60 (neg2 b508) (neg2 b75) (neg2 b68) b6 b444 b10 b59 b18 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d15822 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 450 ∨ ¬ v 58 ∨ v 508 ∨ v 509 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b413 : ¬ v 413 := u10x0 (d15815 v h) b61 (neg2 b58) b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) (neg2 b376) b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  exact u8x8 (d15801 v h) b61 b17 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33) b18

theorem d15823 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 61 ∨ ¬ v 347 ∨ ¬ v 58 ∨ v 17 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b10 : v 10 := u12x2 (d15820 v h) (neg2 b413) (neg2 b61) (neg2 b58) (neg2 b74) b17 b444 (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  exact u5x5 (d10345 v h) b21 (neg2 b347) b445 b443 b444

theorem d15824 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 63 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b61 : v 61 := u13x0 (d15822 v h) b450 (neg2 b58) b508 b509 b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b18
  have b413 : ¬ v 413 := u13x0 (d15823 v h) (neg2 b61) (neg2 b347) (neg2 b58) b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b19 : v 19 := u7x0 (d15325 v h) b550 b578 (neg2 b287) b547 b575 (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d15825 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b8 : v 8 := u8x0 (d15814 v h) (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b63 : ¬ v 63 := u8x0 (d15821 v h) (neg2 b3) (neg2 b20) b444 b60 b18 b69 b476
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : ¬ v 58 := u11x0 (d15824 v h) b63 (neg2 b8) (neg2 b3) (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b59 b18
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b61 : ¬ v 61 := u4x0 (d10402 v h) b68 b69 b70
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b275 : ¬ v 275 := u2x1 h.g26.c2329 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u4x2 (d10299 v h) (neg2 b79) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d15826 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 293 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d15827 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 8 ∨ ¬ v 173 ∨ ¬ v 58 ∨ v 3 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d15828 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 17 ∨ ¬ v 58 ∨ v 3 ∨ v 444 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u3x3 h.g26.c2309 (neg2 b445) (neg2 b275) b17

theorem d15829 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u7x0 (d15825 v h) (neg2 b20) b444 b60 b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b8 : v 8 := u8x0 (d15826 v h) (neg2 b58) b3 (neg2 b20) b444 (neg2 b293) b60 b18
  have b208 : ¬ v 208 := u10x0 (d15827 v h) (neg2 b8) (neg2 b173) (neg2 b58) b3 b444 (neg2 b477) b60 b59 b18
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b413 : v 413 := u7x0 (d15828 v h) b17 (neg2 b58) b3 b444 b60 b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b61 : v 61 := u10x1 (d15815 v h) (neg2 b413) (neg2 b58) b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) (neg2 b376) b18
  have b10 : v 10 := u12x2 (d15820 v h) (neg2 b413) (neg2 b61) (neg2 b58) (neg2 b74) b17 b444 (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b509 : ¬ v 509 := u10x3 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) (neg2 b10) b59
  exact u15x15 (d15817 v h) b329 (neg2 b61) (neg2 b10) (neg2 b68) (neg2 b63) b509 b17 (neg2 b8) (neg2 b20) b444 (neg2 b477) b60 b59 b18 b476

theorem d15830 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 293 ∨ v 60 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b58 : ¬ v 58 := u8x1 (d15826 v h) b8 b3 (neg2 b20) b444 (neg2 b293) b60 b18
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b374 : v 374 := u4x1 (d10298 v h) (neg2 b78) b375 b373
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b17 : ¬ v 17 := u4x0 h.g4.c395 (neg2 b20) (neg2 b49) (neg2 b52)
  exact u3x3 h.g26.c2309 (neg2 b445) (neg2 b275) b17

theorem d15831 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 58 ∨ v 18 ∨ v 3 ∨ v 444 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b413 : v 413 := u7x0 (d15828 v h) b17 (neg2 b58) b3 b444 b60 b18
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d15832 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 8 ∨ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u10x0 (d15827 v h) (neg2 b8) (neg2 b173) (neg2 b58) b3 b444 (neg2 b477) b60 b59 b18
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  exact u6x6 (d15831 v h) b17 (neg2 b58) b18 b3 b444 b60

theorem d15833 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 68 ∨ v 63 ∨ v 3 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 293 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b62 : ¬ v 62 := u4x0 (d10396 v h) b68 b69 b70
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b8 : v 8 := u8x0 (d15830 v h) b3 (neg2 b20) b444 (neg2 b293) b60 b18 b69
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b49 : ¬ v 49 := u7x3 (d10839 v h) (neg2 b20) b63 b525 (neg2 b17) (neg2 b33) (neg2 b378)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b429 : v 429 := u4x1 (d11652 v h) b77 b430 b10
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d15834 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u7x0 (d15825 v h) (neg2 b20) b444 b60 b18 b69 b476
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b63 : ¬ v 63 := u7x0 (d15829 v h) (neg2 b20) b444 b60 b18 b69 b476
  have b8 : v 8 := u8x0 (d15830 v h) b3 (neg2 b20) b444 (neg2 b293) b60 b18 b69
  have b68 : ¬ v 68 := u10x0 (d15832 v h) (neg2 b8) b3 (neg2 b20) b444 (neg2 b477) b60 (neg2 b33) b59 b18
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b17 : ¬ v 17 := u11x0 (d15833 v h) b68 b63 b3 (neg2 b20) b444 (neg2 b293) b60 (neg2 b33) b18 b69
  have b73 : ¬ v 73 := u4x0 (d10471 v h) b17 b68 b69
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b137 : v 137 := u4x1 (d10380 v h) b72 b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b374 : v 374 := u4x1 (d10298 v h) (neg2 b78) b375 b373
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d15835 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  exact u2x2 h.g7.c614 (neg2 b68) b58

theorem d15836 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 329 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b20 : ¬ v 20 := u6x0 (d15834 v h) b444 b60 b18 b69 b476
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  exact u3x3 h.g26.c2311 (neg2 b445) (neg2 b293) b20

theorem d15837 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 36 ∨ ¬ v 63 ∨ ¬ v 3 ∨ v 583 ∨ v 507 ∨ ¬ v 414 ∨ ¬ v 293 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  exact u8x8 (d15526 v h) b36 b584 b614 b586 (neg2 b293) b612 (neg2 b63) b583

theorem d15839 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 375 ∨ ¬ v 414 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d15840 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 17 ∨ v 430 ∨ v 398 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ ¬ v 414 ∨ ¬ v 293 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : v 508 := u9x0 (d15837 v h) b36 (neg2 b63) (neg2 b3) b583 b507 (neg2 b414) (neg2 b293) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b281 : ¬ v 281 := u8x1 (d15782 v h) (neg2 b508) b578 b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b365 : ¬ v 365 := u5x0 (d15839 v h) (neg2 b10) (neg2 b9) (neg2 b375) (neg2 b414)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b586 : v 586 := u8x3 (d15526 v h) b36 b584 b614 (neg2 b293) b612 (neg2 b63) b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d15841 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 36 ∨ v 398 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ v 386 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 376 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b299 : v 299 := u2x1 h.g30.c2602 (neg2 b521)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d15842 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 10 ∨ v 49 ∨ v 17 ∨ v 53 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ ¬ v 477 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b347 : ¬ v 347 := u6x4 (d11674 v h) b53 (neg2 b63) b49 (neg2 b275) b348
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d15843 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 281 ∨ ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 377 ∨ v 8 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d15844 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 9 ∨ v 401 ∨ ¬ v 10 ∨ v 433 ∨ ¬ v 380 ∨ v 60 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d15845 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 554 ∨ ¬ v 51 ∨ v 552 ∨ ¬ v 74 ∨ ¬ v 52 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b28 : v 28 := u6x0 (d4164 v h) b554 b552 (neg2 b293) (neg2 b378) (neg2 b87)
  exact u4x4 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51) (neg2 b52)

theorem d15846 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 437 ∨ ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 381 ∨ ¬ v 52 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b55 : ¬ v 55 := u4x3 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52)
  have b438 : v 438 := u5x2 (d9920 v h) b60 (neg2 b381) b14 b437
  exact u2x2 h.g25.c2262 (neg2 b438) b55

theorem d15847 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 100 ∨ ¬ v 86 ∨ v 22 ∨ ¬ v 61 ∨ v 550 ∨ v 606 ∨ v 603 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u6x6 (d10259 v h) b22 (neg2 b305) (neg2 b100) b604 b603 b606

theorem d15848 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u16x0 (d15840 v h) b17 b430 b398 (neg2 b63) (neg2 b3) (neg2 b68) (neg2 b444) b550 b578 (neg2 b414) (neg2 b293) b60 (neg2 b33) b59 b18
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b281 : ¬ v 281 := u14x0 (d15841 v h) (neg2 b36) b398 (neg2 b20) (neg2 b68) (neg2 b61) b550 b578 b386 (neg2 b52) (neg2 b477) (neg2 b376) b59 b18
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b275 : ¬ v 275 := u12x0 (d15842 v h) (neg2 b10) b49 b17 b53 (neg2 b63) (neg2 b3) (neg2 b68) (neg2 b444) b550 b578 (neg2 b477)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b38 : ¬ v 38 := u4x1 h.g6.c552 (neg2 b36) (neg2 b52) (neg2 b54)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b194 : v 194 := u6x3 (d9844 v h) b79 (neg2 b75) b193 b35 b192
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g6.c554 (neg2 b36) (neg2 b40) (neg2 b52)
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  exact u2x2 h.g26.c2273 (neg2 b442) b56

theorem d15849 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b17 : v 17 := u13x0 (d15848 v h) (neg2 b63) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b508 : v 508 := u9x0 (d15837 v h) b36 (neg2 b63) (neg2 b3) b583 b507 (neg2 b414) (neg2 b293) (neg2 b33)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u8x1 (d15782 v h) (neg2 b508) b578 b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d15850 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 586 ∨ v 37 ∨ v 614 ∨ ¬ v 34 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ v 386 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b299 : ¬ v 299 := u7x2 (d15372 v h) b35 b37 b614 b586 (neg2 b61) b583
  exact u2x2 h.g30.c2602 (neg2 b521) b299

theorem d15851 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 586 ∨ v 614 ∨ v 36 ∨ v 583 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10220 v h) b36 (neg2 b293) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d15852 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 295 ∨ ¬ v 51 ∨ ¬ v 35 ∨ v 614 ∨ v 36 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 382 ∨ v 559 ∨ v 507 ∨ ¬ v 444 ∨ v 506 ∨ ¬ v 52 ∨ ¬ v 293 ∨ ¬ v 378 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b38 : ¬ v 38 := u4x1 h.g6.c548 (neg2 b35) (neg2 b51) (neg2 b54)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  have b89 : ¬ v 89 := u4x1 (d10167 v h) b353 b559 b560
  have b207 : ¬ v 207 := u8x0 (d15845 v h) b554 (neg2 b51) b552 (neg2 b74) (neg2 b52) (neg2 b293) (neg2 b378)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b297 : v 297 := u6x4 (d10028 v h) b89 b298 b295 (neg2 b293) b294
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b28 : v 28 := u3x2 h.g16.c1458 (neg2 b297) (neg2 b94)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b32 : ¬ v 32 := u4x3 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b28)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b505 : v 505 := u5x3 (d9973 v h) (neg2 b66) (neg2 b382) b32 b506
  exact u2x2 h.g29.c2522 (neg2 b505) b48

theorem d15853 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : ¬ v 63 := u12x0 (d15849 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b602 : ¬ v 602 := u3x0 h.g37.c3331 (neg2 b329) b4
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b281 : ¬ v 281 := u18x0 (d15850 v h) b586 b37 b614 (neg2 b34) b63 (neg2 b20) (neg2 b68) (neg2 b61) b550 b578 b386 (neg2 b52) (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b35 : v 35 := u8x0 (d15851 v h) b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b572 : ¬ v 572 := u3x0 h.g34.c3019 (neg2 b61) b6
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b85 : ¬ v 85 := u8x7 (d13343 v h) (neg2 b414) b544 b4 b8 b476 b475 (neg2 b378)
  have b99 : ¬ v 99 := u6x4 (d10249 v h) b8 (neg2 b293) b602 b600 b599
  have b92 : ¬ v 92 := u6x5 (d10193 v h) b8 (neg2 b293) b574 b572 b571
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b295 : ¬ v 295 := u3x0 h.g16.c1442 (neg2 b78) b8
  have b54 : ¬ v 54 := u17x0 (d15852 v h) b295 (neg2 b51) (neg2 b35) b614 b36 b508 (neg2 b20) (neg2 b382) b559 b507 (neg2 b444) b506 (neg2 b52) (neg2 b293) (neg2 b378) b241
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  have b46 : v 46 := u2x1 h.g30.c2626 (neg2 b529)
  have b299 : v 299 := u2x1 h.g30.c2624 (neg2 b529)
  have b41 : ¬ v 41 := u4x2 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b46)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b62 : ¬ v 62 := u9x0 (d15729 v h) (neg2 b299) b614 b586 b36 b37 b583 b242 b241
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d15854 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 325 ∨ ¬ v 36 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ v 518 ∨ v 386 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 376 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b398 : v 398 := u14x2 (d15841 v h) (neg2 b281) (neg2 b36) (neg2 b20) (neg2 b68) (neg2 b61) b550 b578 b386 (neg2 b52) (neg2 b477) (neg2 b376) b59 b18
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b52)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b97 : ¬ v 97 := u5x2 (d10234 v h) (neg2 b281) b50 b592 b591
  have b90 : ¬ v 90 := u5x2 (d10178 v h) (neg2 b281) b50 b564 b563
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u6x6 (d10063 v h) b90 b328 b325 b324 b327 (neg2 b323)

theorem d15855 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 37 ∨ ¬ v 10 ∨ v 193 ∨ v 35 ∨ v 433 ∨ v 17 ∨ ¬ v 36 ∨ v 63 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 414 ∨ ¬ v 52 ∨ v 603 ∨ v 547 ∨ v 60 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b299 : ¬ v 299 := u7x2 (d15372 v h) b35 b37 b614 b586 (neg2 b61) b583
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b275 : ¬ v 275 := u7x3 (d15522 v h) b17 b550 b578 b576 b548 (neg2 b68)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b22 : ¬ v 22 := u4x1 h.g4.c412 (neg2 b20) (neg2 b52) (neg2 b54)
  have b38 : ¬ v 38 := u4x1 h.g6.c552 (neg2 b36) (neg2 b52) (neg2 b54)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b172 : v 172 := u5x2 (d8224 v h) b35 b193 b192 (neg2 b444)
  have b194 : v 194 := u6x3 (d9844 v h) b79 (neg2 b75) b193 b35 b192
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  exact u9x9 (d15847 v h) b19 (neg2 b100) (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547

theorem d15856 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 509 ∨ ¬ v 10 ∨ v 433 ∨ ¬ v 36 ∨ ¬ v 380 ∨ ¬ v 52 ∨ ¬ v 477 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b434 : v 434 := u5x3 (d9916 v h) b60 (neg2 b380) b12 b433
  exact u2x2 h.g25.c2251 (neg2 b434) b54

theorem d15857 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 305 ∨ v 311 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ v 547 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b86 : ¬ v 86 := u5x1 (d10143 v h) b305 b548 b547 b550
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15858 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 39 ∨ v 35 ∨ v 433 ∨ v 421 ∨ ¬ v 36 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 414 ∨ ¬ v 52 ∨ ¬ v 477 ∨ v 603 ∨ v 547 ∨ v 575 ∨ v 60 ∨ ¬ v 33 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b509 : v 509 := u21x0 (d15855 v h) b37 (neg2 b10) b193 b35 b433 b17 (neg2 b36) b63 (neg2 b20) (neg2 b444) b550 b578 b606 (neg2 b414) (neg2 b52) b603 b547 b60 b70 b69
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b305 : ¬ v 305 := u9x0 (d15856 v h) (neg2 b509) (neg2 b10) b433 (neg2 b36) (neg2 b380) (neg2 b52) (neg2 b477) b60
  have b19 : v 19 := u9x0 (d15857 v h) b305 b311 (neg2 b68) (neg2 b61) b550 b578 b547 b575
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : v 614 := u7x1 (d15587 v h) b35 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d15859 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 21 ∨ v 311 ∨ ¬ v 299 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ v 547 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d15860 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ v 8 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b444 : v 444 := u6x0 (d15836 v h) (neg2 b329) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u12x0 (d15849 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b36 : v 36 := u13x0 (d15853 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b281 : ¬ v 281 := u16x0 (d15854 v h) b325 (neg2 b36) b63 (neg2 b20) (neg2 b68) (neg2 b61) b550 b578 b518 b386 (neg2 b52) (neg2 b477) (neg2 b376) b59 b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b10 : ¬ v 10 := u23x0 (d15858 v h) b39 b35 b433 b421 (neg2 b36) b63 (neg2 b3) (neg2 b20) (neg2 b444) b550 b578 b606 (neg2 b414) (neg2 b52) (neg2 b477) b603 b547 b575 b60 (neg2 b33) b70 b69
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b19 : v 19 := u10x0 (d15859 v h) b21 b311 (neg2 b299) (neg2 b68) (neg2 b61) b550 b578 b547 b575
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b23 : ¬ v 23 := u4x1 h.g4.c381 (neg2 b19) (neg2 b43) (neg2 b47)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b43) (neg2 b47)
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b614 : v 614 := u7x1 (d15587 v h) b35 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b90 : ¬ v 90 := u3x1 h.g10.c904 (neg2 b172) b51
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d10112 v h) b90 (neg2 b365) b367 b366 b369

theorem d15861 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b444 : v 444 := u6x0 (d15836 v h) (neg2 b329) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u7x0 (d15860 v h) (neg2 b20) b8 b60 b18 b69 b476
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b207 : ¬ v 207 := u4x1 h.g41.c3764 (neg2 b137) (neg2 b414) (neg2 b477)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b36 : ¬ v 36 := u4x1 h.g6.c535 (neg2 b33) (neg2 b49) (neg2 b52)
  have b17 : ¬ v 17 := u4x0 h.g4.c395 (neg2 b20) (neg2 b49) (neg2 b52)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b508 : ¬ v 508 := u7x0 (d15703 v h) b550 b578 b17 (neg2 b275) (neg2 b68) (neg2 b444)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u8x8 (d15851 v h) b35 b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241

theorem d15862 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 550 ∨ ¬ v 414 ∨ ¬ v 293 ∨ v 547 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : v 548 := u6x3 (d10146 v h) (neg2 b293) b20 (neg2 b86) b547 b550
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b508 : ¬ v 508 := u3x1 (d15331 v h) (neg2 b548) (neg2 b444)
  have b19 : v 19 := u3x2 h.g32.c2763 (neg2 b548) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d15863 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 509 ∨ ¬ v 10 ∨ ¬ v 63 ∨ ¬ v 3 ∨ ¬ v 36 ∨ v 62 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 494 ∨ v 482 ∨ ¬ v 329 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b508 : ¬ v 508 := u8x0 (d15782 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  exact u5x5 (d9961 v h) (neg2 b63) (neg2 b379) b493 b494 b29

theorem d15864 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ ¬ v 61 ∨ v 550 ∨ v 578 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u8x8 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378) b20

theorem d15865 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 10 ∨ ¬ v 63 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b281 : ¬ v 281 := u17x0 (d15863 v h) b509 (neg2 b10) (neg2 b63) (neg2 b3) (neg2 b36) b62 (neg2 b68) (neg2 b444) b494 b482 (neg2 b329) (neg2 b477) (neg2 b376) (neg2 b33) b59 b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b53 : ¬ v 53 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b51)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b275 : ¬ v 275 := u12x0 (d15842 v h) (neg2 b10) b49 b17 b53 (neg2 b63) (neg2 b3) (neg2 b68) (neg2 b444) b550 b578 (neg2 b477)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b38 : ¬ v 38 := u4x1 h.g6.c552 (neg2 b36) (neg2 b52) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b51) (neg2 b54)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b172 : v 172 := u5x2 (d8224 v h) b35 b193 b192 (neg2 b444)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u6x6 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547 b550

theorem d15866 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 63 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b509 : v 509 := u14x0 (d15865 v h) (neg2 b10) (neg2 b63) (neg2 b3) b20 (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b28 : v 28 := u9x3 (d15594 v h) b27 b610 b582 b207 (neg2 b61) (neg2 b293) b607 b579
  have b53 : ¬ v 53 := u4x3 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52)
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b97 : ¬ v 97 := u5x1 (d8303 v h) b53 (neg2 b299) (neg2 b63) b591
  have b104 : ¬ v 104 := u5x2 (d10293 v h) (neg2 b299) b53 b620 b619
  have b90 : ¬ v 90 := u5x2 (d10181 v h) (neg2 b299) b53 b564 b563
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d15867 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 20 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ ¬ v 293 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b576 : ¬ v 576 := u3x0 (d15334 v h) (neg2 b508) (neg2 b444)
  exact u8x8 (d11670 v h) (neg2 b293) b550 b578 b576 b548 (neg2 b75) (neg2 b378) b20

theorem d15868 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 398 ∨ ¬ v 34 ∨ ¬ v 10 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 379 ∨ v 386 ∨ v 494 ∨ v 482 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b45 : ¬ v 45 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  exact u5x5 (d9960 v h) b62 (neg2 b379) b493 b494 b29

theorem d15869 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 63 ∨ ¬ v 10 ∨ ¬ v 3 ∨ ¬ v 36 ∨ v 20 ∨ v 583 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 380 ∨ ¬ v 381 ∨ ¬ v 444 ∨ v 550 ∨ v 578 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b508 : ¬ v 508 := u7x0 (d15867 v h) b20 (neg2 b444) b550 b578 (neg2 b293) (neg2 b378)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b281 : ¬ v 281 := u14x0 (d15868 v h) b398 (neg2 b34) (neg2 b10) (neg2 b3) b62 (neg2 b379) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b299 : ¬ v 299 := u7x2 (d15372 v h) b35 b37 b614 b586 (neg2 b61) b583
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b534 : v 534 := u5x3 (d9992 v h) b63 (neg2 b381) b39 b533
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b55 : v 55 := u2x1 h.g30.c2640 (neg2 b534)
  have b23 : ¬ v 23 := u4x1 h.g4.c409 (neg2 b19) (neg2 b51) (neg2 b55)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b548 : v 548 := u8x4 (d11670 v h) (neg2 b293) b550 b578 b576 (neg2 b75) (neg2 b378) b20
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b54 : ¬ v 54 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51)
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b38 : v 38 := u5x2 (d9988 v h) b63 (neg2 b380) b529 b530
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d15870 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 610 ∨ v 582 ∨ ¬ v 509 ∨ ¬ v 10 ∨ ¬ v 3 ∨ ¬ v 36 ∨ v 207 ∨ v 62 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 386 ∨ v 494 ∨ v 482 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b398 : v 398 := u14x1 (d15868 v h) (neg2 b281) (neg2 b34) (neg2 b10) (neg2 b3) b62 (neg2 b379) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d15871 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 39 ∨ v 35 ∨ v 437 ∨ v 421 ∨ ¬ v 41 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b41) (neg2 b43)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b41) (neg2 b47)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b438 : v 438 := u5x2 (d9920 v h) b60 (neg2 b381) b14 b437
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  exact u4x4 h.g6.c577 (neg2 b43) (neg2 b47) (neg2 b51) (neg2 b55)

theorem d15872 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b63 : ¬ v 63 := u13x1 (d15866 v h) (neg2 b10) (neg2 b3) b20 (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b509 : v 509 := u21x0 (d15869 v h) b63 (neg2 b10) (neg2 b3) (neg2 b36) b20 b583 b507 (neg2 b379) (neg2 b377) (neg2 b380) (neg2 b381) (neg2 b444) b550 b578 b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b281 : ¬ v 281 := u21x0 (d15870 v h) b610 b582 (neg2 b509) (neg2 b10) (neg2 b3) (neg2 b36) b207 b62 b607 b579 (neg2 b379) (neg2 b377) (neg2 b61) b386 b494 b482 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b347 : v 347 := u10x0 (d15871 v h) b39 b35 b437 b421 (neg2 b41) b63 (neg2 b3) (neg2 b58) b60
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u7x7 (d15587 v h) b35 b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583

theorem d15873 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 564 ∨ v 592 ∨ v 620 ∨ ¬ v 53 ∨ ¬ v 29 ∨ v 331 ∨ v 591 ∨ v 563 ∨ v 619 ∨ v 330 ∨ ¬ v 329 ∨ ¬ v 477 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b97 : ¬ v 97 := u5x2 (d10234 v h) (neg2 b281) b50 b592 b591
  have b90 : ¬ v 90 := u5x2 (d10178 v h) (neg2 b281) b50 b564 b563
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d15874 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 333 ∨ v 564 ∨ v 620 ∨ v 331 ∨ v 49 ∨ v 330 ∨ ¬ v 329 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  exact u2x2 h.g19.c1743 (neg2 b334) b104

theorem d15875 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 53 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 490 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b489 : v 489 := u5x4 (d9957 v h) (neg2 b61) (neg2 b377) b490 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b45 : ¬ v 45 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b43)
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b281 : ¬ v 281 := u13x0 (d15873 v h) b564 b592 b620 (neg2 b53) (neg2 b29) b331 b591 b563 b619 b330 (neg2 b329) (neg2 b477)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b275 : ¬ v 275 := u8x0 (d15874 v h) b333 b564 b620 b331 b49 b330 (neg2 b329)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b103 : ¬ v 103 := u4x2 (d10468 v h) b41 (neg2 b323) b616
  have b96 : ¬ v 96 := u4x2 (d10466 v h) b41 (neg2 b323) b588
  have b89 : ¬ v 89 := u4x2 (d10464 v h) b41 (neg2 b323) b560
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  exact u6x6 (d10028 v h) b89 b298 b295 (neg2 b293) b297 b294

theorem d15876 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 28 ∨ ¬ v 53 ∨ ¬ v 509 ∨ v 207 ∨ v 607 ∨ v 579 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 61 ∨ v 386 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b25 : ¬ v 25 := u5x3 (d9345 v h) (neg2 b281) (neg2 b33) (neg2 b509) (neg2 b477)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b27 : v 27 := u9x0 (d15594 v h) b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d15877 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b508 : ¬ v 508 := u7x0 (d15867 v h) b20 (neg2 b444) b550 b578 (neg2 b293) (neg2 b378)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b10 : ¬ v 10 := u12x0 (d15872 v h) (neg2 b3) b20 (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b28 : ¬ v 28 := u4x0 h.g5.c495 (neg2 b29) (neg2 b52) (neg2 b53)
  have b63 : ¬ v 63 := u14x0 (d15875 v h) (neg2 b53) (neg2 b509) (neg2 b3) (neg2 b19) (neg2 b36) (neg2 b68) (neg2 b444) b490 (neg2 b329) (neg2 b52) (neg2 b477) b60 (neg2 b33)
  have b281 : ¬ v 281 := u15x0 (d15876 v h) b28 (neg2 b53) (neg2 b509) b207 b607 b579 (neg2 b379) (neg2 b377) (neg2 b61) b386 (neg2 b477) (neg2 b376) (neg2 b33) b59
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b35 : ¬ v 35 := u9x0 (d15843 v h) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)
  have b39 : ¬ v 39 := u8x0 (d15846 v h) b437 (neg2 b36) (neg2 b3) (neg2 b381) (neg2 b52) b60 (neg2 b33)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b41 : ¬ v 41 := u10x5 (d15871 v h) b347 b39 b35 b437 b421 b63 (neg2 b3) (neg2 b58) b60
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b23 : ¬ v 23 := u4x1 h.g4.c381 (neg2 b19) (neg2 b43) (neg2 b47)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b548 : v 548 := u8x4 (d11670 v h) (neg2 b293) b550 b578 b576 (neg2 b75) (neg2 b378) b20
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b46 : ¬ v 46 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43)
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b529 : ¬ v 529 := u2x0 h.g30.c2626 b46
  have b30 : v 30 := u5x2 (d9965 v h) (neg2 b64) (neg2 b380) b497 b498
  have b38 : v 38 := u5x2 (d9988 v h) b63 (neg2 b380) b529 b530
  exact u4x4 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d15878 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b444 : v 444 := u6x0 (d15836 v h) (neg2 b329) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b20 : ¬ v 20 := u6x0 (d15861 v h) b8 b60 b18 b69 b476
  have b36 : v 36 := u9x0 (d15862 v h) b20 (neg2 b68) (neg2 b444) b550 (neg2 b414) (neg2 b293) b547 b241
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b3 : ¬ v 3 := u11x0 (d15877 v h) b20 (neg2 b68) (neg2 b444) b8 (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b275 : ¬ v 275 := u2x1 h.g25.c2203 (neg2 b417)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d15879 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 36 ∨ v 28 ∨ ¬ v 50 ∨ ¬ v 68 ∨ ¬ v 52 ∨ v 20 ∨ v 444 ∨ ¬ v 477 ∨ v 443 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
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
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b7 : v 7 := u3x2 h.g16.c1441 (neg2 b295) (neg2 b58)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d15880 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ v 36 ∨ v 28 ∨ ¬ v 413 ∨ ¬ v 68 ∨ ¬ v 52 ∨ v 61 ∨ v 422 ∨ v 20 ∨ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 443 ∨ v 60 ∨ ¬ v 33 ∨ v 241 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b41 : ¬ v 41 := u4x2 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b43)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b86 : ¬ v 86 := u12x11 (d13493 v h) b36 b297 b345 (neg2 b102) b343 b342 b295 b294 b20 b476 b475
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d15881 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 413 ∨ ¬ v 68 ∨ ¬ v 52 ∨ v 61 ∨ v 430 ∨ v 422 ∨ v 418 ∨ v 20 ∨ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b28 : ¬ v 28 := u4x1 h.g5.c485 (neg2 b26) (neg2 b50) (neg2 b52)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b63 : ¬ v 63 := u11x0 (d15879 v h) b36 b28 (neg2 b50) (neg2 b68) (neg2 b52) b20 b444 (neg2 b477) b443 b18
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b3 : ¬ v 3 := u18x0 (d15880 v h) (neg2 b35) b36 b28 (neg2 b413) (neg2 b68) (neg2 b52) b61 b422 b20 b444 (neg2 b8) (neg2 b477) b443 b60 (neg2 b33) b241 b476
  have b17 : v 17 := u6x0 (d15831 v h) (neg2 b58) b18 b3 b444 b60
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d15882 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 52 ∨ v 61 ∨ v 430 ∨ v 422 ∨ v 418 ∨ v 414 ∨ v 20 ∨ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b36 : v 36 := u17x0 (d15881 v h) (neg2 b413) (neg2 b68) (neg2 b52) b61 b430 b422 b418 b20 b444 (neg2 b8) (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x0 h.g6.c541 (neg2 b36) (neg2 b50) (neg2 b52)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b508 : ¬ v 508 := u7x2 (d15449 v h) (neg2 b173) b445 (neg2 b477) b443 b444 b476
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15883 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 173 ∨ ¬ v 35 ∨ ¬ v 413 ∨ v 548 ∨ ¬ v 52 ∨ v 61 ∨ v 20 ∨ v 444 ∨ ¬ v 8 ∨ ¬ v 293 ∨ v 547 ∨ v 443 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b172 : v 172 := u3x1 (d10332 v h) b6 b173
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b19 : v 19 := u8x7 (d5860 v h) (neg2 b293) b20 (neg2 b86) b548 b444 b547 b443
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d15886 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 509 ∨ v 61 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b20 : ¬ v 20 := u6x0 (d15834 v h) b444 b60 b18 b69 b476
  have b329 : ¬ v 329 := u6x1 (d15836 v h) b444 b60 b18 b69 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b68 : ¬ v 68 := u16x0 (d15882 v h) (neg2 b52) b61 b430 b422 b418 b414 b20 b444 (neg2 b8) (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b65 : ¬ v 65 := u4x0 (d10399 v h) b68 b69 b70
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b64 : ¬ v 64 := u4x0 (d10397 v h) b68 b69 b70
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b77 : ¬ v 77 := u5x1 (d10408 v h) b49 b68 b69 b70
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b475 : ¬ v 475 := u4x0 (d15683 v h) (neg2 b35) (neg2 b377) (neg2 b33)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b93 : ¬ v 93 := u11x10 (d12765 v h) b576 b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u14x14 (d15883 v h) (neg2 b3) b173 (neg2 b35) (neg2 b413) b548 (neg2 b52) b61 b20 b444 (neg2 b8) (neg2 b293) b547 b443 (neg2 b33)

theorem d15887 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 61 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b20 : ¬ v 20 := u6x0 (d15834 v h) b444 b60 b18 b69 b476
  have b329 : ¬ v 329 := u6x1 (d15836 v h) b444 b60 b18 b69 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b68 : ¬ v 68 := u16x0 (d15882 v h) (neg2 b52) b61 b430 b422 b418 b414 b20 b444 (neg2 b8) (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b3 : ¬ v 3 := u8x0 (d15886 v h) b509 b61 b444 b60 b18 b69 b476
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b72 : ¬ v 72 := u4x1 (d10472 v h) b3 b68 b69
  have b275 : ¬ v 275 := u2x1 h.g25.c2203 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b375 : v 375 := u4x2 (d10298 v h) (neg2 b78) b374 b373
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d15888 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b329 : ¬ v 329 := u6x1 (d15836 v h) b444 b60 b18 b69 b476
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b20 : ¬ v 20 := u6x0 (d15834 v h) b444 b60 b18 b69 b476
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b68 : ¬ v 68 := u16x0 (d15882 v h) (neg2 b52) b61 b430 b422 b418 b414 b20 b444 (neg2 b8) (neg2 b477) b60 (neg2 b33) b59 b18 b476
  have b63 : ¬ v 63 := u4x0 (d10549 v h) b68 b69 b70
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b509 : v 509 := u7x0 (d15887 v h) b61 b444 b60 b18 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b36 : v 36 := u3x2 h.g29.c2564 (neg2 b509) (neg2 b293)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  exact u10x10 (d15575 v h) (neg2 b281) (neg2 b8) b385 (neg2 b509) (neg2 b477) (neg2 b379) (neg2 b378) (neg2 b376) (neg2 b10) b59

theorem d15889 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 281 ∨ ¬ v 68 ∨ v 294 ∨ v 282 ∨ ¬ v 75 ∨ v 414 ∨ v 20 ∨ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 443 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b95 : ¬ v 95 := u5x3 (d11656 v h) b36 b20 (neg2 b75) b206
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u6x5 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b4 : ¬ v 4 := u5x4 (d15473 v h) (neg2 b374) (neg2 b8) (neg2 b281) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b295 : v 295 := u7x3 (d10031 v h) b20 (neg2 b86) b298 (neg2 b293) b297 b294
  have b285 : v 285 := u7x6 (d10018 v h) (neg2 b86) b18 (neg2 b281) b286 b283 b282
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41) (neg2 b44)

theorem d15890 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b20 : ¬ v 20 := u6x0 (d15834 v h) b444 b60 b18 b69 b476
  have b329 : ¬ v 329 := u6x1 (d15836 v h) b444 b60 b18 b69 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b61 : v 61 := u6x0 (d15888 v h) b444 b60 b18 b69 b476
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b19 : v 19 := u7x1 (d15645 v h) (neg2 b61) (neg2 b335) (neg2 b281) (neg2 b68) b444 b18
  have b3 : ¬ v 3 := u14x0 (d15889 v h) (neg2 b281) (neg2 b68) b294 b282 (neg2 b75) b414 b20 b444 (neg2 b8) (neg2 b477) b443 (neg2 b33) b18
  have b17 : v 17 := u6x0 (d15831 v h) (neg2 b58) b18 b3 b444 b60
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  exact u2x2 h.g30.c2604 (neg2 b521) b43

theorem d15891 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ ¬ v 508 ∨ ¬ v 281 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 477 ∨ ¬ v 376 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b548 : ¬ v 548 := u3x0 (d15331 v h) (neg2 b508) (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b578 : v 578 := u8x2 (d15782 v h) (neg2 b508) (neg2 b281) b550 (neg2 b68) (neg2 b444) (neg2 b376) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d15892 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 544 ∨ ¬ v 7 ∨ v 329 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b550 : v 550 := u11x0 (d15891 v h) (neg2 b508) (neg2 b281) b17 (neg2 b68) (neg2 b444) (neg2 b477) (neg2 b376) (neg2 b33) b18 b476
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b586 : ¬ v 586 := u3x0 h.g36.c3161 (neg2 b353) b38
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  exact u14x14 (d15764 v h) (neg2 b508) (neg2 b7) (neg2 b281) b544 b614 b586 (neg2 b3) (neg2 b8) (neg2 b68) (neg2 b444) b60 (neg2 b33) b18 b476

theorem d15893 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 45 ∨ ¬ v 21 ∨ v 422 ∨ ¬ v 20 ∨ ¬ v 377 ∨ ¬ v 8 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d15894 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ v 612 ∨ v 19 ∨ v 508 ∨ ¬ v 45 ∨ ¬ v 7 ∨ ¬ v 281 ∨ v 36 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 293 ∨ v 60 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b578 : v 578 := u8x2 (d15784 v h) b19 (neg2 b281) b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b86 : ¬ v 86 := u6x2 (d10147 v h) (neg2 b281) b18 b548 b547 b550
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b614 : ¬ v 614 := u11x0 (d15397 v h) (neg2 b8) (neg2 b7) (neg2 b45) b410 (neg2 b347) b509 b508 (neg2 b382) b60 b59
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b102 : ¬ v 102 := u5x4 (d10276 v h) b36 (neg2 b293) b614 b612
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d15895 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 34 ∨ v 508 ∨ ¬ v 45 ∨ ¬ v 7 ∨ v 329 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 293 ∨ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b550 : v 550 := u16x0 (d15894 v h) b612 b19 b508 (neg2 b45) (neg2 b7) (neg2 b281) b36 b17 (neg2 b68) (neg2 b61) (neg2 b8) (neg2 b293) b60 b59 b18
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b323 : ¬ v 323 := u3x1 h.g32.c2777 (neg2 b550) b17
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b614 : ¬ v 614 := u11x0 (d15397 v h) (neg2 b8) (neg2 b7) (neg2 b45) b410 (neg2 b347) b509 b508 (neg2 b382) b60 b59
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b586 : v 586 := u9x2 (d15692 v h) b34 b614 b612 b584 (neg2 b281) b583 b242 b241
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  exact u4x4 h.g6.c527 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d15896 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 329 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b63 : v 63 := u5x0 (d9984 v h) (neg2 b378) b36 b526 b525
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b508 : ¬ v 508 := u14x0 (d15892 v h) b544 (neg2 b7) b329 b17 (neg2 b3) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b33) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b51 : v 51 := u9x0 (d15593 v h) b52 b349 (neg2 b347) (neg2 b61) (neg2 b293) b591 b563 b619
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b19 : ¬ v 19 := u8x0 (d15893 v h) (neg2 b45) (neg2 b21) b422 (neg2 b20) (neg2 b377) (neg2 b8) b60
  have b35 : v 35 := u17x0 (d15895 v h) b19 b34 b508 (neg2 b45) (neg2 b7) b329 b17 (neg2 b3) (neg2 b68) (neg2 b61) (neg2 b8) (neg2 b293) b60 (neg2 b33) b59 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b53 : v 53 := u6x0 (d11674 v h) (neg2 b63) b49 (neg2 b275) (neg2 b347) b348
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  exact u4x4 h.g6.c575 (neg2 b43) (neg2 b45) (neg2 b51) (neg2 b53)

theorem d15897 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 329 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b550 : v 550 := u11x0 (d15891 v h) (neg2 b508) (neg2 b281) b17 (neg2 b68) (neg2 b444) (neg2 b477) (neg2 b376) (neg2 b33) b18 b476
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b323 : ¬ v 323 := u3x1 h.g32.c2777 (neg2 b550) b17
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b7 : ¬ v 7 := u14x2 (d15892 v h) (neg2 b508) b544 b329 b17 (neg2 b3) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b33) b18 b476
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d15898 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 35 ∨ ¬ v 347 ∨ v 36 ∨ v 583 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u8x8 (d15851 v h) b35 b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241

theorem d15899 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 19 ∨ ¬ v 281 ∨ v 17 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u8x8 (d15784 v h) b19 (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18

theorem d15900 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 508 ∨ ¬ v 52 ∨ v 329 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b37 : v 37 := u8x0 (d15898 v h) b35 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b323 : ¬ v 323 := u8x0 (d15899 v h) b19 (neg2 b281) b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u8x2 (d15804 v h) b323 (neg2 b51) (neg2 b52) (neg2 b378) (neg2 b377) b393 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b34 : v 34 := u17x2 (d15895 v h) b35 b19 b508 (neg2 b45) (neg2 b7) b329 b17 (neg2 b3) (neg2 b68) (neg2 b61) (neg2 b8) (neg2 b293) b60 (neg2 b33) b59 b18
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d15901 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 564 ∨ v 592 ∨ v 620 ∨ ¬ v 347 ∨ v 349 ∨ v 49 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d15902 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 546 ∨ v 544 ∨ ¬ v 347 ∨ ¬ v 52 ∨ ¬ v 281 ∨ v 414 ∨ ¬ v 3 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 376 ∨ v 59 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b275 : ¬ v 275 := u8x0 (d15901 v h) b564 b592 b620 (neg2 b347) b349 b49 b348
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b2 : ¬ v 2 := u5x2 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b50) (neg2 b52)

theorem d15903 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b52 : v 52 := u14x0 (d15896 v h) b329 (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b508 : ¬ v 508 := u14x0 (d15897 v h) b329 b17 (neg2 b3) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b35 : v 35 := u15x0 (d15900 v h) b508 (neg2 b52) b329 (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b61) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b38 : ¬ v 38 := u8x0 (d15689 v h) (neg2 b43) (neg2 b35) b434 (neg2 b3) (neg2 b380) b60 (neg2 b33)
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b51 : v 51 := u14x0 (d15902 v h) b546 b544 (neg2 b347) (neg2 b52) (neg2 b281) b414 (neg2 b3) (neg2 b68) (neg2 b61) (neg2 b8) (neg2 b376) b59 b138
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b323 : ¬ v 323 := u8x0 (d15899 v h) b19 (neg2 b281) b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b578 : v 578 := u8x2 (d15784 v h) b19 (neg2 b281) b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b389 : v 389 := u8x2 (d15804 v h) b323 (neg2 b51) (neg2 b52) (neg2 b378) (neg2 b377) b393 b59
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b534 : ¬ v 534 := u2x0 h.g30.c2639 (neg2 b359)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b63 : ¬ v 63 := u6x1 (d11674 v h) b53 b49 (neg2 b275) (neg2 b347) b348
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  exact u4x4 h.g6.c521 (neg2 b35) (neg2 b39) (neg2 b43) (neg2 b47)

theorem d15904 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b329 : v 329 := u13x0 (d15903 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b584 : ¬ v 584 := u3x0 (d15525 v h) (neg2 b444) (neg2 b508)
  have b281 : ¬ v 281 := u11x2 (d15891 v h) b550 (neg2 b508) b17 (neg2 b68) (neg2 b444) (neg2 b477) (neg2 b376) (neg2 b33) b18 b476
  have b275 : ¬ v 275 := u7x4 (d15703 v h) (neg2 b508) b550 b578 b17 (neg2 b68) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b614 : v 614 := u8x2 (d15526 v h) b36 b584 b586 (neg2 b293) b612 (neg2 b63) b583
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d15905 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 546 ∨ v 430 ∨ v 398 ∨ ¬ v 34 ∨ v 550 ∨ v 578 ∨ v 386 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b63 : ¬ v 63 := u16x4 (d15840 v h) b36 b17 b430 b398 (neg2 b3) (neg2 b68) (neg2 b444) b550 b578 (neg2 b414) (neg2 b293) b60 (neg2 b33) b59 b18
  have b52 : ¬ v 52 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b51)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  exact u2x2 h.g30.c2618 (neg2 b526) b52

theorem d15906 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 20 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u5x0 (d15890 v h) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b329 : v 329 := u13x0 (d15903 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b508 : ¬ v 508 := u13x0 (d15904 v h) (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18 b476
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b281 : ¬ v 281 := u19x0 (d15905 v h) b546 b430 b398 (neg2 b34) b550 b578 b386 (neg2 b3) (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b378) (neg2 b33) b59 b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b63 : ¬ v 63 := u16x4 (d15840 v h) b36 b17 b430 b398 (neg2 b3) (neg2 b68) (neg2 b444) b550 b578 (neg2 b414) (neg2 b293) b60 (neg2 b33) b59 b18
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  have b35 : v 35 := u8x0 (d15851 v h) b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  have b275 : ¬ v 275 := u7x3 (d15522 v h) b17 b550 b578 b576 b548 (neg2 b68)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b295 : v 295 := u17x1 (d15852 v h) (neg2 b54) (neg2 b51) (neg2 b35) b614 b36 b508 (neg2 b20) (neg2 b382) b559 b507 (neg2 b444) b506 (neg2 b52) (neg2 b293) (neg2 b378) b241
  exact u3x3 h.g16.c1441 (neg2 b295) (neg2 b58) b7

theorem d15908 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 413 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 73 ∨ ¬ v 477 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b4 : v 4 := u8x1 (d15638 v h) b3 (neg2 b323) b544 (neg2 b68) (neg2 b73) b60 b18
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26)
  exact u3x3 h.g28.c2439 (neg2 b477) (neg2 b305) b30

theorem d15909 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b544 : v 544 := u9x0 (d15908 v h) (neg2 b413) (neg2 b85) b3 (neg2 b68) (neg2 b73) (neg2 b477) b60 b18
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b17 : v 17 := u8x3 (d15899 v h) (neg2 b323) b19 (neg2 b281) (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b46 : ¬ v 46 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d15910 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 550 ∨ v 578 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ v 60 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b19 : v 19 := u8x0 (d15784 v h) (neg2 b281) b578 b550 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b14 : ¬ v 14 := u4x1 h.g2.c189 (neg2 b8) (neg2 b20) (neg2 b23)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  exact u2x2 h.g9.c806 (neg2 b149) (neg2 b100)

theorem d15911 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 25 ∨ ¬ v 173 ∨ ¬ v 61 ∨ ¬ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x0 (d13048 v h) (neg2 b508) b476 b207 (neg2 b173) b206
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d15912 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 374 ∨ v 550 ∨ v 578 ∨ v 606 ∨ ¬ v 93 ∨ v 182 ∨ ¬ v 20 ∨ ¬ v 444 ∨ ¬ v 8 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b184 : v 184 := u13x1 (d15731 v h) b17 (neg2 b93) b182 (neg2 b374) b550 b578 (neg2 b275) (neg2 b8) (neg2 b20) (neg2 b444) b70 b69
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b604 : v 604 := u5x3 (d10487 v h) (neg2 b275) b17 (neg2 b100) b606
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  exact u2x2 h.g38.c3353 (neg2 b604) b66

theorem d15913 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b444 : v 444 := u5x0 (d15890 v h) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u6x0 (d15906 v h) (neg2 b20) b60 b18 b69 b476
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : v 329 := u9x0 (d15909 v h) b3 (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : ¬ v 281 := u10x0 (d15910 v h) b550 b578 b3 (neg2 b20) (neg2 b68) (neg2 b444) (neg2 b8) b60 b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b508 : ¬ v 508 := u6x0 (d15911 v h) (neg2 b25) (neg2 b173) (neg2 b61) (neg2 b33) b476
  have b17 : v 17 := u12x0 (d15912 v h) (neg2 b374) b550 b578 b606 (neg2 b93) b182 (neg2 b20) (neg2 b444) (neg2 b8) b70 b69
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b63 : v 63 := u7x1 (d10839 v h) (neg2 b20) b525 (neg2 b49) (neg2 b17) (neg2 b33) (neg2 b378)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d15914 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 136 ∨ ¬ v 2 ∨ v 36 ∨ v 20 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 60 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b7 : v 7 := u3x2 h.g23.c2059 (neg2 b374) (neg2 b293)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b295 : v 295 := u9x1 (d15592 v h) b36 b28 b20 (neg2 b374) (neg2 b444) (neg2 b293) b70 b69
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  exact u4x4 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d15915 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 20 ∨ ¬ v 444 ∨ ¬ v 477 ∨ v 60 ∨ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10328 v h) (neg2 b68) b173
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b414 : v 414 := u10x0 (d15914 v h) (neg2 b136) (neg2 b2) b36 b20 (neg2 b444) (neg2 b477) b60 b70 b69
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : v 550 := u9x4 (d15862 v h) b36 b20 (neg2 b68) (neg2 b444) (neg2 b414) (neg2 b293) b547 b241
  exact u3x3 h.g32.c2778 (neg2 b550) (neg2 b329) b18

theorem d15916 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 36 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b544 : v 544 := u9x0 (d15908 v h) (neg2 b413) (neg2 b85) b3 (neg2 b68) (neg2 b73) (neg2 b477) b60 b18
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  exact u2x2 h.g25.c2259 (neg2 b437) b47

theorem d15917 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 23 ∨ ¬ v 65 ∨ ¬ v 19 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d15918 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 18 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b33 : v 33 := u4x0 (d15619 v h) b18 b69 b476
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b477 : v 477 := u5x0 (d15798 v h) b60 b18 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b8 : v 8 := u5x0 (d15878 v h) b60 b18 b69 b476
  have b444 : v 444 := u5x0 (d15890 v h) b60 b18 b69 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b20 : ¬ v 20 := u5x0 (d15913 v h) b60 b18 b69 b476
  have b36 : v 36 := u7x0 (d15915 v h) b20 (neg2 b444) (neg2 b477) b60 b18 b69
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : v 329 := u9x0 (d15916 v h) (neg2 b36) (neg2 b68) (neg2 b444) (neg2 b8) (neg2 b477) b60 (neg2 b33) b18
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b576 : v 576 := u6x2 (d10201 v h) (neg2 b293) b20 b578 b575 (neg2 b93)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b544 : ¬ v 544 := u5x0 (d15917 v h) (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b61)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b413 : ¬ v 413 := u9x1 (d15908 v h) b544 (neg2 b85) b3 (neg2 b68) (neg2 b73) (neg2 b477) b60 b18
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b2 : ¬ v 2 := u4x0 h.g0.c9 (neg2 b7) (neg2 b4) (neg2 b8)
  have b42 : ¬ v 42 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b46)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d15919 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 413 ∨ ¬ v 27 ∨ ¬ v 102 ∨ v 614 ∨ v 485 ∨ v 61 ∨ v 414 ∨ ¬ v 3 ∨ ¬ v 379 ∨ ¬ v 376 ∨ v 411 ∨ ¬ v 60 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d15920 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 49 ∨ v 413 ∨ v 78 ∨ v 158 ∨ ¬ v 27 ∨ ¬ v 102 ∨ v 36 ∨ v 485 ∨ v 61 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 341 ∨ v 148 ∨ v 599 ∨ v 543 ∨ v 507 ∨ ¬ v 379 ∨ ¬ v 376 ∨ v 411 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b602 : ¬ v 602 := u3x0 h.g37.c3333 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b508 : ¬ v 508 := u16x0 (d15919 v h) (neg2 b17) (neg2 b49) b413 (neg2 b27) (neg2 b102) b614 b485 b61 b414 (neg2 b3) (neg2 b379) (neg2 b376) b411 (neg2 b60) (neg2 b33)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b4 : v 4 := u14x0 (d13080 v h) (neg2 b33) b78 b602 b546 b543 b599 (neg2 b509) (neg2 b17) b148 (neg2 b3) (neg2 b85) b18 (neg2 b60)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b6 : ¬ v 6 := u4x1 h.g2.c204 (neg2 b4) (neg2 b26) (neg2 b27)
  exact u7x7 (d11822 v h) b546 b12 b10 b414 (neg2 b287) b6 (neg2 b85)

theorem d15921 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 485 ∨ v 61 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 3 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b7 : v 7 := u3x2 h.g20.c1813 (neg2 b343) (neg2 b58)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b17 : ¬ v 17 := u23x0 (d15920 v h) (neg2 b49) b413 b78 b158 (neg2 b27) (neg2 b102) b36 b485 b61 b8 (neg2 b3) (neg2 b341) b148 b599 b543 b507 (neg2 b379) (neg2 b376) b411 (neg2 b60) (neg2 b33) b18
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b51 : ¬ v 51 := u4x3 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d15922 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 20 ∨ v 477 ∨ ¬ v 93 ∨ v 177 ∨ ¬ v 58 ∨ v 604 ∨ v 576 ∨ v 444 ∨ ¬ v 57 ∨ ¬ v 378 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b179 : v 179 := u11x1 (d15539 v h) b17 (neg2 b7) (neg2 b323) (neg2 b20) (neg2 b93) b177 b576 b444 (neg2 b58) (neg2 b57)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b317 : v 317 := u5x0 (d10255 v h) (neg2 b100) b604 b603 b606
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  exact u3x3 h.g26.c2315 (neg2 b445) (neg2 b317) b24

theorem d15923 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 3 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b7 : v 7 := u3x2 h.g20.c1813 (neg2 b343) (neg2 b58)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b295 : ¬ v 295 := u3x0 h.g16.c1446 (neg2 b83) b52
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b61 : v 61 := u13x2 (d15921 v h) b36 b485 b8 (neg2 b20) (neg2 b3) b477 (neg2 b68) (neg2 b60) (neg2 b33) b59 b18 b476
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b323 : ¬ v 323 := u4x1 (d10446 v h) b25 b477 b476
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u5x5 (d10590 v h) b9 b375 b373 (neg2 b299) (neg2 b379)

theorem d15924 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ v 476 ∨ ¬ v 3 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 33 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u11x0 (d15923 v h) (neg2 b17) (neg2 b20) (neg2 b3) b477 (neg2 b68) (neg2 b60) (neg2 b33) b59 b18 b476
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d15925 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 3 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b17 : v 17 := u13x0 (d15922 v h) (neg2 b20) b477 (neg2 b93) b177 (neg2 b58) b604 b576 b444 (neg2 b57) (neg2 b378) b59 b476
  exact u10x10 (d15924 v h) (neg2 b17) (neg2 b20) b476 (neg2 b3) b477 (neg2 b68) (neg2 b60) (neg2 b33) b59 b18

theorem d15926 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b20 : ¬ v 20 := u10x0 (d15925 v h) (neg2 b3) b477 (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b612 : v 612 := u11x4 (d13281 v h) b20 b614 (neg2 b341) b475 b476 (neg2 b378) (neg2 b93) b576 b444 (neg2 b102)
  have b414 : ¬ v 414 := u9x0 (d13719 v h) b576 b8 b476 b575 b18 b475 b20 (neg2 b93)
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b6 : v 6 := u8x2 (d12669 v h) b62 b475 b8 b544 b4 (neg2 b85) b20
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d15927 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 544 ∨ v 413 ∨ v 414 ∨ v 411 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  exact u6x6 (d15529 v h) (neg2 b544) b414 b413 (neg2 b34) b411 (neg2 b508)

theorem d15928 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 397 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 379 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d15929 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 27 ∨ v 36 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 477 ∨ ¬ v 93 ∨ v 507 ∨ ¬ v 379 ∨ v 443 ∨ v 475 ∨ v 575 ∨ v 576 ∨ v 444 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b21 : ¬ v 21 := u8x0 (d15928 v h) b397 (neg2 b49) (neg2 b7) (neg2 b17) (neg2 b20) (neg2 b379) b59
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  exact u5x5 (d10364 v h) (neg2 b359) b31 b477 b476 b475

theorem d15930 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 477 ∨ ¬ v 68 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b3 : ¬ v 3 := u9x0 (d15926 v h) b477 (neg2 b68) (neg2 b60) (neg2 b378) (neg2 b33) b59 b18 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10328 v h) (neg2 b68) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b17 : v 17 := u13x0 (d15922 v h) (neg2 b20) b477 (neg2 b93) b177 (neg2 b58) b604 b576 b444 (neg2 b57) (neg2 b378) b59 b476
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b281 : ¬ v 281 := u9x0 (d15428 v h) (neg2 b27) (neg2 b93) b576 b477 (neg2 b58) b444 b18 b476
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b7 : v 7 := u3x2 h.g20.c1813 (neg2 b343) (neg2 b58)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b295 : ¬ v 295 := u3x0 h.g16.c1446 (neg2 b83) b52
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b508 : v 508 := u18x0 (d15929 v h) (neg2 b49) (neg2 b7) (neg2 b27) b36 (neg2 b17) (neg2 b20) b477 (neg2 b93) b507 (neg2 b379) b443 b475 b575 b576 b444 b59 b476
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b275 : ¬ v 275 := u5x1 (d10476 v h) b3 b546 b544 (neg2 b85)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b26 : v 26 := u5x3 (d9953 v h) (neg2 b60) (neg2 b376) b485 b486
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u4x4 (d10446 v h) b25 (neg2 b323) b477 b476

theorem d15931 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 34 ∨ v 20 ∨ v 3 ∨ v 477 ∨ v 207 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 58 ∨ v 206 ∨ v 576 ∨ v 444 ∨ v 324 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b2 : ¬ v 2 := u4x0 h.g1.c93 (neg2 b7) (neg2 b34) (neg2 b36)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b328 : v 328 := u7x2 (d10068 v h) b3 (neg2 b85) b325 b324 b327 (neg2 b323)
  have b52 : ¬ v 52 := u4x3 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b50)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  exact u5x5 (d10315 v h) b52 (neg2 b104) b208 b207 b206

theorem d15932 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 3 ∨ v 477 ∨ v 207 ∨ ¬ v 93 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d15600 v h) b18
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u11x4 (d13281 v h) b20 b614 (neg2 b341) b475 b476 (neg2 b378) (neg2 b93) b576 b444 (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b17 : v 17 := u17x0 (d15931 v h) (neg2 b34) b20 b3 b477 b207 (neg2 b93) (neg2 b85) (neg2 b58) b206 b576 b444 b324 (neg2 b378) (neg2 b33) b59 b476
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  exact u2x2 h.g26.c2341 (neg2 b453) b42

theorem d15933 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 10 ∨ v 81 ∨ v 346 ∨ v 345 ∨ v 268 ∨ v 36 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 341 ∨ v 258 ∨ ¬ v 58 ∨ v 342 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 378 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b343 : ¬ v 343 := u3x0 h.g20.c1813 (neg2 b58) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b45 : ¬ v 45 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44) (neg2 b48)

theorem d15934 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 277 ∨ ¬ v 7 ∨ ¬ v 508 ∨ v 414 ∨ v 413 ∨ ¬ v 208 ∨ ¬ v 8 ∨ v 3 ∨ ¬ v 341 ∨ ¬ v 382 ∨ ¬ v 379 ∨ v 411 ∨ v 615 ∨ ¬ v 85 ∨ ¬ v 60 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b276 : ¬ v 276 := u2x0 h.g14.c1291 (neg2 b60)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b323 : ¬ v 323 := u3x1 h.g31.c2736 (neg2 b546) b3
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b44 : ¬ v 44 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b45)
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : v 280 := u7x2 (d10011 v h) b3 (neg2 b85) b277 b276 b279 (neg2 b275)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b616 : v 616 := u5x4 (d10281 v h) b44 (neg2 b341) (neg2 b103) b615
  have b66 : v 66 := u2x1 h.g39.c3476 (neg2 b616)
  have b42 : v 42 := u3x2 h.g39.c3479 (neg2 b616) (neg2 b60)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b16 : v 16 := u5x1 (d10421 v h) (neg2 b66) b414 b413 b411
  have b48 : ¬ v 48 := u4x3 h.g6.c517 (neg2 b34) (neg2 b40) (neg2 b42)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  exact u5x5 (d9726 v h) b59 (neg2 b382) b409 b410 b15

theorem d15935 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 414 ∨ v 413 ∨ v 346 ∨ ¬ v 27 ∨ v 345 ∨ v 268 ∨ ¬ v 208 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 3 ∨ v 477 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 58 ∨ v 576 ∨ v 444 ∨ ¬ v 60 ∨ ¬ v 378 ∨ ¬ v 33 ∨ v 59 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b76 : v 76 := u2x0 h.g14.c1281 (neg2 b60)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b544 : ¬ v 544 := u6x1 (d15927 v h) (neg2 b508) b413 b414 b411 (neg2 b60)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b7 : v 7 := u17x0 (d15933 v h) (neg2 b10) b81 b346 b345 b268 b36 (neg2 b8) (neg2 b20) (neg2 b341) b258 (neg2 b58) b342 (neg2 b73) (neg2 b76) (neg2 b378) b59
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b275 : ¬ v 275 := u17x0 (d15934 v h) b277 (neg2 b7) (neg2 b508) b414 b413 (neg2 b208) (neg2 b8) b3 (neg2 b341) (neg2 b382) (neg2 b379) b411 b615 (neg2 b85) (neg2 b60) b59
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b28 : ¬ v 28 := u4x3 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b22 : ¬ v 22 := u4x1 h.g3.c313 (neg2 b17) (neg2 b25) (neg2 b30)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b578 : v 578 := u6x3 (d10202 v h) b22 (neg2 b305) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

end Cached8101.AsymSevenEight
