import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup24

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13476 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b243 : v 243 := u9x0 (d13469 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b34 : ¬ v 34 := u9x0 (d13473 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b102 : ¬ v 102 := u9x0 (d13475 v h) (neg2 b208) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b27 : v 27 := u24x0 (d13471 v h) (neg2 b81) b35 (neg2 b95) b193 (neg2 b94) (neg2 b29) b508 b336 b288 (neg2 b75) (neg2 b74) b79 b444 b443 b21 b476 b475 b507 b583 b19 b242 (neg2 b86) b241
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b347 : ¬ v 347 := u18x0 (d13472 v h) b9 b584 b35 (neg2 b95) (neg2 b29) b508 (neg2 b379) b444 b7 b443 b21 b476 b475 b507 b583 b1 (neg2 b84)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d13479 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 27 ∨ v 33 ∨ ¬ v 377 ∨ v 63 ∨ v 62 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b489 : ¬ v 489 := u2x0 h.g28.c2477 (neg2 b287)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b490 : v 490 := u5x2 (d9956 v h) b62 (neg2 b377) b27 b489
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d13480 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 33 ∨ ¬ v 377 ∨ v 63 ∨ v 444 ∨ v 62 ∨ v 443 ∨ v 21 ∨ v 20 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b445 : ¬ v 445 := u9x0 (d13479 v h) b27 b33 (neg2 b377) b63 b62 b21 (neg2 b3) (neg2 b6)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13481 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 25 ∨ v 26 ∨ v 62 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d13482 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 29 ∨ ¬ v 377 ∨ v 63 ∨ v 7 ∨ v 62 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b27 : v 27 := u11x0 (d13480 v h) b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b42 : ¬ v 42 := u5x3 (d8910 v h) (neg2 b375) (neg2 b335) (neg2 b329) (neg2 b43)
  exact u2x2 h.g28.c2467 (neg2 b485) b42

theorem d13483 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 33 ∨ ¬ v 548 ∨ v 444 ∨ ¬ v 378 ∨ v 20 ∨ v 476 ∨ v 475 ∨ v 19 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  exact u3x3 h.g32.c2766 (neg2 b548) (neg2 b65) b23

theorem d13484 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b208 : ¬ v 208 := u8x0 (d13476 v h) b7 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b34 : ¬ v 34 := u11x0 (d13482 v h) (neg2 b29) (neg2 b377) b63 b7 b62 (neg2 b378) b21 b20 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b544 : v 544 := u10x2 (d13378 v h) b475 (neg2 b378) b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b193 : ¬ v 193 := u10x0 (d13483 v h) (neg2 b33) (neg2 b548) b444 (neg2 b378) b20 b476 b475 b19 (neg2 b17)
  have b30 : ¬ v 30 := u18x1 (d13467 v h) b35 b34 (neg2 b102) b193 (neg2 b29) (neg2 b377) (neg2 b75) b63 b79 b444 b443 b21 b19 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b376)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b93 : ¬ v 93 := u9x8 (d12124 v h) (neg2 b64) b575 b443 b20 b19 b22 b30 b475
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : ¬ v 329 := u3x1 h.g34.c3034 (neg2 b574) b4
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d13485 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 411 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d13486 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 29 ∨ ¬ v 377 ∨ v 276 ∨ v 63 ∨ v 444 ∨ ¬ v 7 ∨ v 62 ∨ v 443 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b27 : v 27 := u11x0 (d13480 v h) b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b347 : ¬ v 347 := u12x0 (d13460 v h) b276 b63 b279 b9 b280 b33 b444 b443 b21 b173 (neg2 b69)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d13487 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u7x0 (d13484 v h) (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b276 : ¬ v 276 := u2x0 h.g15.c1295 (neg2 b64)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b34 : ¬ v 34 := u13x0 (d13486 v h) (neg2 b29) (neg2 b377) b276 b63 b444 (neg2 b7) b62 b443 b21 b20 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b193 : ¬ v 193 := u10x0 (d13483 v h) (neg2 b33) (neg2 b548) b444 (neg2 b378) b20 b476 b475 b19 (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b30 : ¬ v 30 := u18x1 (d13467 v h) b35 b34 (neg2 b102) b193 (neg2 b29) (neg2 b377) (neg2 b75) b63 b79 b444 b443 b21 b19 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b376)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b93 : ¬ v 93 := u9x8 (d12124 v h) (neg2 b64) b575 b443 b20 b19 b22 b30 b475
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b189 : v 189 := u6x2 (d9841 v h) b79 (neg2 b74) b188 b187 b27
  have b100 : v 100 := u2x1 h.g11.c957 (neg2 b189)
  have b101 : ¬ v 101 := u2x1 h.g11.c958 (neg2 b189)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b208 : v 208 := u5x2 (d10322 v h) (neg2 b100) b20 b207 b206
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b81 : ¬ v 81 := u24x1 (d13471 v h) b27 b35 (neg2 b95) b193 (neg2 b94) (neg2 b29) b508 b336 b288 (neg2 b75) (neg2 b74) b79 b444 b443 b21 b476 b475 b507 b583 b19 b242 (neg2 b86) b241
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b80 : v 80 := u6x0 (d9860 v h) (neg2 b72) b218 b219 b8 b217
  have b337 : ¬ v 337 := u3x0 h.g20.c1771 (neg2 b80) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d13488 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b7 : v 7 := u7x0 (d13484 v h) (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b276 : ¬ v 276 := u2x0 h.g15.c1295 (neg2 b64)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b29 : v 29 := u9x8 (d5688 v h) b508 b20 b507 b475 b443 b444 b476 b21
  have b34 : ¬ v 34 := u13x0 (d13486 v h) (neg2 b29) (neg2 b377) b276 b63 b444 (neg2 b7) b62 b443 b21 b20 b173 (neg2 b69)
  have b33 : v 33 := u12x0 (d13468 v h) b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b193 : ¬ v 193 := u10x0 (d13483 v h) (neg2 b33) (neg2 b548) b444 (neg2 b378) b20 b476 b475 b19 (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b336 : ¬ v 336 := u2x0 h.g20.c1757 (neg2 b64)
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b79 : ¬ v 79 := u2x1 h.g32.c2760 (neg2 b548)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b102 : ¬ v 102 := u8x0 (d13487 v h) b27 (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b81 : v 81 := u16x0 (d13397 v h) (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : ¬ v 94 := u24x5 (d13471 v h) b27 (neg2 b81) b35 (neg2 b95) b193 (neg2 b29) b508 b336 b288 (neg2 b75) (neg2 b74) b79 b444 b443 b21 b476 b475 b507 b583 b19 b242 (neg2 b86) b241
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d13489 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b7 : v 7 := u7x0 (d13484 v h) (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b27 : v 27 := u7x0 (d13488 v h) (neg2 b378) b21 b20 b476 b173 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13490 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 27 ∨ ¬ v 102 ∨ ¬ v 7 ∨ v 443 ∨ v 337 ∨ v 289 ∨ v 444 ∨ v 336 ∨ v 288 ∨ v 19 ∨ v 207 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : ¬ v 94 := u12x0 (d6234 v h) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19 b27
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d13491 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 8 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 80 ∨ v 20 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 17 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d13492 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 229 ∨ ¬ v 7 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 81 ∨ v 80 ∨ v 21 ∨ v 227 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 17 ∨ v 207 ∨ v 257 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b35) (neg2 b39)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d13493 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 297 ∨ v 345 ∨ ¬ v 102 ∨ v 343 ∨ v 342 ∨ v 295 ∨ v 294 ∨ v 20 ∨ v 476 ∨ v 475 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b341 : ¬ v 341 := u7x4 (d10087 v h) b20 (neg2 b86) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10031 v h) b20 (neg2 b86) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13494 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : ¬ v 378 := u6x0 (d13489 v h) b21 b20 b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b7 : v 7 := u13x2 (d12916 v h) b20 b378 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b547 : v 547 := u9x4 (d6282 v h) b548 b444 b475 (neg2 b86) b443 b20 b476 b19
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b35 : ¬ v 35 := u18x0 (d13492 v h) b229 (neg2 b7) (neg2 b75) (neg2 b73) (neg2 b72) b81 b80 b21 b227 (neg2 b3) b217 (neg2 b17) b207 b257 (neg2 b6) (neg2 b5) b206
  have b27 : v 27 := u12x11 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b36 : v 36 := u12x0 (d13493 v h) b297 b345 (neg2 b102) b343 b342 b295 b294 b20 b476 b475 (neg2 b86)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d13495 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 33 ∨ v 63 ∨ v 7 ∨ v 62 ∨ v 443 ∨ ¬ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13496 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 29 ∨ ¬ v 379 ∨ v 7 ∨ v 9 ∨ v 476 ∨ v 475 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b293 : ¬ v 293 := u7x2 (d12746 v h) b9 (neg2 b379) b7 b1 (neg2 b347) (neg2 b84)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13497 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ ¬ v 378 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b21 : v 21 := u5x0 (d13494 v h) b20 b476 b173 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b29 : ¬ v 29 := u10x0 (d13495 v h) b33 b63 b7 b62 b443 (neg2 b21) b20 b173 (neg2 b69)
  have b347 : ¬ v 347 := u9x0 (d13496 v h) b29 (neg2 b379) b7 b9 b476 b475 b1 (neg2 b84)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13498 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 34 ∨ v 63 ∨ v 7 ∨ v 62 ∨ v 443 ∨ ¬ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u6x0 (d12877 v h) b20 b7 b373 (neg2 b172) (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13499 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b21 : v 21 := u5x0 (d13494 v h) b20 b476 b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u7x0 (d13497 v h) b7 (neg2 b378) b20 b476 b173 (neg2 b69)
  have b29 : ¬ v 29 := u10x0 (d13498 v h) b34 b63 b7 b62 b443 (neg2 b21) b20 b173 (neg2 b69)
  have b347 : ¬ v 347 := u9x0 (d13496 v h) b29 (neg2 b379) b7 b9 b476 b475 b1 (neg2 b84)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b477 : ¬ v 477 := u3x0 h.g28.c2438 (neg2 b299) b29
  have b341 : ¬ v 341 := u9x0 (d12912 v h) b413 b20 (neg2 b378) b7 b373 (neg2 b137) (neg2 b172) (neg2 b69)
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13500 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 102 ∨ v 258 ∨ v 248 ∨ v 35 ∨ v 36 ∨ ¬ v 34 ∨ v 444 ∨ v 443 ∨ v 20 ∨ v 507 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b508 : v 508 := u5x3 (d10121 v h) b35 (neg2 b335) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b612 : ¬ v 612 := u7x0 (d12527 v h) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)
  exact u5x5 (d10276 v h) b36 (neg2 b293) b614 b612 (neg2 b102)

theorem d13501 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 378 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b7 : v 7 := u6x0 (d13499 v h) (neg2 b378) b20 b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b293 : ¬ v 293 := u13x0 (d13500 v h) (neg2 b102) b258 b248 b35 b36 (neg2 b34) b444 b443 b20 b507 (neg2 b18) (neg2 b2)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : v 509 := u12x6 (d12923 v h) (neg2 b341) b258 b248 b35 b36 (neg2 b34) (neg2 b378) b20 (neg2 b2) (neg2 b18) (neg2 b102)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13502 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 444 ∨ v 62 ∨ v 443 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13503 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 508 ∨ v 35 ∨ v 29 ∨ v 444 ∨ v 443 ∨ v 20 ∨ v 476 ∨ v 475 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b347 : ¬ v 347 := u5x0 (d10362 v h) b29 b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u3x3 h.g29.c2563 (neg2 b509) (neg2 b287) b35

theorem d13504 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 35 ∨ v 507 ∨ v 29 ∨ v 444 ∨ v 443 ∨ v 20 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b477 : v 477 := u10x0 (d13503 v h) b508 b35 b29 b444 b443 b20 b476 b475 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u5x5 (d10121 v h) b35 (neg2 b335) b509 b508 b507

theorem d13505 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 8 ∨ ¬ v 378 ∨ v 476 ∨ v 475 ∨ v 4 ∨ ¬ v 85 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : ¬ v 414 := u8x0 (d13343 v h) b544 b4 b8 b476 b475 (neg2 b378) (neg2 b85)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b341 : ¬ v 341 := u7x2 (d12894 v h) b8 (neg2 b281) (neg2 b378) b544 b4 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13506 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 33 ∨ v 63 ∨ v 34 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  exact u8x8 (d13465 v h) b63 b518 b514 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d13507 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b21 : v 21 := u5x0 (d13494 v h) b20 b476 b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b62 : ¬ v 62 := u7x3 (d6884 v h) (neg2 b378) (neg2 b86) b475 b476 b19 b20
  have b7 : v 7 := u6x0 (d13499 v h) (neg2 b378) b20 b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b34 : ¬ v 34 := u6x0 (d13501 v h) (neg2 b378) b20 b476 b173 (neg2 b69)
  have b29 : ¬ v 29 := u9x0 (d13502 v h) b444 b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b35 : v 35 := u9x1 (d13504 v h) b508 b507 b29 b444 b443 b20 b476 b475
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b477 : v 477 := u5x2 (d10362 v h) (neg2 b347) b29 b476 b475
  have b413 : v 413 := u8x4 (d11484 v h) (neg2 b347) b10 b9 (neg2 b379) (neg2 b137) b373 (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u3x3 h.g24.c2185 (neg2 b413) (neg2 b293) b8

theorem d13508 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 102 ∨ v 443 ∨ ¬ v 94 ∨ ¬ v 7 ∨ v 337 ∨ v 289 ∨ v 444 ∨ v 343 ∨ v 342 ∨ v 336 ∨ v 295 ∨ v 294 ∨ v 288 ∨ v 20 ∨ v 476 ∨ v 475 ∨ v 19 ∨ v 207 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b27 : v 27 := u16x1 (d13490 v h) (neg2 b34) (neg2 b102) (neg2 b7) b443 b337 b289 b444 b336 b288 b19 b207 (neg2 b5) (neg2 b86) (neg2 b2) b206
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  exact u12x12 (d13493 v h) b36 b297 b345 (neg2 b102) b343 b342 b295 b294 b20 b476 b475 (neg2 b86)

theorem d13509 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 334 ∨ v 286 ∨ ¬ v 380 ∨ ¬ v 94 ∨ v 331 ∨ v 283 ∨ v 330 ∨ v 282 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d13510 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b378 : ¬ v 378 := u5x0 (d13507 v h) b20 b476 b173 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u13x2 (d12916 v h) b20 b378 b476 (neg2 b6) b373 (neg2 b2) (neg2 b137) b1 (neg2 b172) (neg2 b18) (neg2 b73) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b21 : v 21 := u5x0 (d13494 v h) b20 b476 b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b547 : v 547 := u8x6 (d9525 v h) b20 (neg2 b86) (neg2 b62) b476 b443 b19 b475
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b34 : ¬ v 34 := u23x0 (d13508 v h) (neg2 b102) b443 (neg2 b94) (neg2 b7) b337 b289 b444 b343 b342 b336 b295 b294 b288 b20 b476 b475 b19 b207 (neg2 b5) (neg2 b86) (neg2 b2) b206
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b26 : v 26 := u11x0 (d13509 v h) b334 b286 (neg2 b380) (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u12x12 (d13493 v h) b36 b297 b345 (neg2 b102) b343 b342 b295 b294 b20 b476 b475 (neg2 b86)

theorem d13511 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u5x0 (d13494 v h) b20 b476 b173 (neg2 b69)
  have b378 : ¬ v 378 := u5x0 (d13507 v h) b20 b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b443 : v 443 := u5x0 (d13510 v h) b20 b476 b173 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b443)
  have b375 : ¬ v 375 := u4x2 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b443)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d13512 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 508 ∨ v 33 ∨ v 36 ∨ ¬ v 378 ∨ v 7 ∨ v 507 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d13513 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 33 ∨ v 36 ∨ ¬ v 378 ∨ v 7 ∨ v 476 ∨ v 475 ∨ v 507 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b341 : ¬ v 341 := u8x0 (d13512 v h) b508 b33 b36 (neg2 b378) b7 b507 b59
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  exact u2x2 h.g23.c2101 (neg2 b394) b323

theorem d13514 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 544 ∨ ¬ v 540 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d13515 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 508 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 20 ∨ v 476 ∨ v 475 ∨ v 507 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u9x9 (d13513 v h) b508 b33 b36 (neg2 b378) b7 b476 b475 b507 b59

theorem d13516 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 36 ∨ v 34 ∨ v 508 ∨ ¬ v 378 ∨ v 8 ∨ v 507 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b509 : v 509 := u5x2 (d10124 v h) b36 (neg2 b341) b508 b507
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d13517 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 508 ∨ ¬ v 378 ∨ v 8 ∨ v 476 ∨ v 475 ∨ v 507 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b341 : ¬ v 341 := u8x0 (d13516 v h) b36 b34 b508 (neg2 b378) b8 b507 b60
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d13518 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 443 ∨ v 33 ∨ v 34 ∨ v 63 ∨ v 444 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 86 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  exact u12x12 (d13468 v h) b33 b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)

theorem d13519 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 378 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : v 544 := u10x2 (d13378 v h) b475 (neg2 b378) b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b63 : ¬ v 63 := u5x0 (d13514 v h) (neg2 b544) (neg2 b540) (neg2 b6) (neg2 b5)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u11x0 (d13515 v h) b508 (neg2 b378) b7 (neg2 b20) b476 b475 b507 (neg2 b17) (neg2 b18) b59
  have b36 : v 36 := u9x0 (d13517 v h) b34 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b62 : ¬ v 62 := u3x1 h.g31.c2682 (neg2 b540) b7
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b29 : v 29 := u9x1 (d13496 v h) (neg2 b347) (neg2 b379) b7 b9 b476 b475 b1 (neg2 b84)
  have b293 : ¬ v 293 := u7x2 (d12746 v h) b9 (neg2 b379) b7 b1 (neg2 b347) (neg2 b84)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  exact u7x7 (d13481 v h) b293 b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d13520 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b544 : v 544 := u10x2 (d13378 v h) b475 (neg2 b378) b4 b373 b8 b7 b476 (neg2 b137) (neg2 b69)
  have b63 : ¬ v 63 := u5x0 (d13514 v h) (neg2 b544) (neg2 b540) (neg2 b6) (neg2 b5)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u11x0 (d13515 v h) b508 (neg2 b378) b7 (neg2 b20) b476 b475 b507 (neg2 b17) (neg2 b18) b59
  have b36 : v 36 := u9x0 (d13517 v h) b34 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b21 : ¬ v 21 := u5x0 (d13519 v h) (neg2 b378) b476 b173 (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  exact u12x12 (d13468 v h) b33 b34 b63 b444 b443 b547 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)

theorem d13521 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b444 : ¬ v 444 := u15x0 (d12888 v h) b36 (neg2 b34) b7 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b75) (neg2 b69)
  have b509 : v 509 := u21x4 (d12890 v h) b378 b95 b36 (neg2 b34) b7 b476 b227 (neg2 b3) b252 (neg2 b17) b257 (neg2 b6) b373 (neg2 b5) (neg2 b2) b1 (neg2 b18) b229 (neg2 b75) (neg2 b84)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : v 614 := u10x2 (d13273 v h) b612 b81 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13522 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 21 ∨ v 374 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b411 : v 411 := u5x1 (d13485 v h) (neg2 b444) (neg2 b137) (neg2 b172) b60
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u8x8 (d11781 v h) (neg2 b411) b374 (neg2 b379) b375 (neg2 b5) (neg2 b6) (neg2 b137) (neg2 b69)

theorem d13523 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 21 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d13524 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 508 ∨ v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u5x0 (d13523 v h) b21 b476 b173 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b444 : ¬ v 444 := u5x0 (d13522 v h) b21 b374 b173 (neg2 b69)
  have b34 : ¬ v 34 := u6x0 (d13521 v h) b21 b443 b476 b173 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b299 : ¬ v 299 := u13x4 (d12917 v h) (neg2 b341) b425 b8 (neg2 b62) b7 b544 b4 (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b84)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b547 : v 547 := u12x5 (d13464 v h) (neg2 b347) b33 b34 b444 b443 b21 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d13525 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 546 ∨ ¬ v 542 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d13526 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b444 : ¬ v 444 := u5x0 (d13522 v h) b21 b374 b173 (neg2 b69)
  have b34 : ¬ v 34 := u6x0 (d13521 v h) b21 b443 b476 b173 (neg2 b69)
  have b33 : ¬ v 33 := u5x0 (d13523 v h) b21 b476 b173 (neg2 b69)
  have b63 : v 63 := u11x4 (d13518 v h) b21 b443 b33 b34 b444 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b341 : ¬ v 341 := u7x0 (d13524 v h) b508 b21 b443 b476 b173 (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b347 : ¬ v 347 := u5x0 (d13525 v h) (neg2 b546) (neg2 b542) (neg2 b6) (neg2 b5)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b547 : v 547 := u6x4 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b550
  have b380 : ¬ v 380 := u7x6 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69)
  exact u2x2 h.g31.c2744 (neg2 b547) b380

theorem d13527 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 36 ∨ v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : v 508 := u6x0 (d13526 v h) b21 b443 b476 b173 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b33 : ¬ v 33 := u5x0 (d13523 v h) b21 b476 b173 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b34 : ¬ v 34 := u6x0 (d13521 v h) b21 b443 b476 b173 (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b444 : ¬ v 444 := u5x0 (d13522 v h) b21 b374 b173 (neg2 b69)
  have b63 : v 63 := u11x4 (d13518 v h) b21 b443 b33 b34 b444 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b596 : ¬ v 596 := u3x0 h.g37.c3276 (neg2 b62) b7
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b380 : ¬ v 380 := u11x3 (d13509 v h) b26 b334 b286 (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)
  have b547 : ¬ v 547 := u2x0 h.g31.c2744 b380
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  have b98 : ¬ v 98 := u5x1 (d10239 v h) b317 b595 b596 b598
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d13528 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : v 508 := u6x0 (d13526 v h) b21 b443 b476 b173 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b33 : ¬ v 33 := u5x0 (d13523 v h) b21 b476 b173 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b34 : ¬ v 34 := u6x0 (d13521 v h) b21 b443 b476 b173 (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b444 : ¬ v 444 := u5x0 (d13522 v h) b21 b374 b173 (neg2 b69)
  have b63 : v 63 := u11x4 (d13518 v h) b21 b443 b33 b34 b444 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b600 : ¬ v 600 := u3x0 h.g37.c3317 (neg2 b62) b8
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b477 : v 477 := u7x0 (d13527 v h) (neg2 b36) b21 b443 b476 b173 (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b99 : ¬ v 99 := u6x4 (d10249 v h) b8 (neg2 b293) b602 b600 b599
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b380 : ¬ v 380 := u11x3 (d13509 v h) b26 b334 b286 (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b547 : ¬ v 547 := u2x0 h.g31.c2744 b380
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b13 : v 13 := u10x5 (d6137 v h) (neg2 b293) (neg2 b84) b540 b28 b579 (neg2 b94) b539 b580 b7
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u3x3 h.g32.c2782 (neg2 b550) (neg2 b359) b23

theorem d13529 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b508 : v 508 := u6x0 (d13526 v h) b21 b443 b476 b173 (neg2 b69)
  have b36 : ¬ v 36 := u6x0 (d13528 v h) b21 b443 b476 b173 (neg2 b69)
  exact u3x3 h.g29.c2556 (neg2 b508) (neg2 b62) b36

theorem d13530 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 229 ∨ ¬ v 444 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  exact u15x15 (d12888 v h) (neg2 b444) b36 (neg2 b34) b7 b227 (neg2 b3) b252 (neg2 b6) b373 (neg2 b2) (neg2 b172) (neg2 b18) b229 (neg2 b75) (neg2 b69)

theorem d13531 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 11 ∨ ¬ v 22 ∨ ¬ v 102 ∨ v 355 ∨ v 307 ∨ v 544 ∨ v 354 ∨ v 306 ∨ ¬ v 75 ∨ v 58 ∨ ¬ v 20 ∨ v 543 ∨ ¬ v 17 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b353 : ¬ v 353 := u6x4 (d10103 v h) b11 (neg2 b91) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10045 v h) b11 (neg2 b91) b310 b307 b306
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d13532 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 10 ∨ v 9 ∨ v 378 ∨ v 252 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d13533 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 21 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b34 : ¬ v 34 := u6x0 (d13530 v h) b229 (neg2 b444) b476 b173 (neg2 b69)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13534 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 33 ∨ v 9 ∨ v 540 ∨ v 373 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d13536 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 378 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 257 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  exact u16x16 (d13397 v h) b81 (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247

theorem d13537 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 410 ∨ v 22 ∨ v 444 ∨ ¬ v 95 ∨ v 612 ∨ v 443 ∨ ¬ v 102 ∨ v 367 ∨ v 544 ∨ v 540 ∨ v 366 ∨ v 8 ∨ v 7 ∨ v 476 ∨ v 475 ∨ v 543 ∨ v 90 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 5 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b317 : ¬ v 317 := u12x1 (d12980 v h) (neg2 b341) b410 b544 b1 (neg2 b6) (neg2 b5) b543 b8 b7 (neg2 b85) (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  exact u3x3 h.g22.c2013 (neg2 b369) (neg2 b95) b40

theorem d13538 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : v 21 := u5x0 (d13529 v h) b443 b476 b173 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b444 : ¬ v 444 := u5x0 (d13533 v h) (neg2 b21) b476 b173 (neg2 b69)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b477 : v 477 := u23x0 (d13537 v h) b410 b22 b444 (neg2 b95) b612 b443 (neg2 b102) b367 b544 b540 b366 b8 b7 b476 b475 b543 b90 (neg2 b6) (neg2 b85) (neg2 b5) b1 (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b321 : v 321 := u10x2 (d12521 v h) (neg2 b137) b414 b413 (neg2 b317) b373 (neg2 b17) (neg2 b18) b318 (neg2 b69)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b40 : v 40 := u3x2 h.g18.c1641 (neg2 b321) (neg2 b95)
  exact u4x4 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d13539 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : v 20 := u4x0 (d13511 v h) b476 b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : ¬ v 378 := u4x0 (d13520 v h) b476 b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b443 : v 443 := u4x0 (d13538 v h) b476 b173 (neg2 b69)
  have b21 : v 21 := u11x1 (d11718 v h) (neg2 b443) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b375 : ¬ v 375 := u4x2 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b443)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b37 : ¬ v 37 := u8x1 (d11655 v h) (neg2 b20) (neg2 b95) b206 (neg2 b85) (neg2 b3) (neg2 b17) (neg2 b21)
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b219 : v 219 := u17x1 (d11623 v h) (neg2 b13) b228 b381 b262 (neg2 b5) (neg2 b6) (neg2 b172) (neg2 b443) b227 b222 (neg2 b2) b212 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b299 : ¬ v 299 := u7x4 (d11739 v h) b37 (neg2 b95) (neg2 b102) b301 b89 b300
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b293 : ¬ v 293 := u10x0 (d6143 v h) (neg2 b84) b15 b540 b607 b28 (neg2 b101) b539 b608 b7
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13542 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 9 ∨ v 81 ∨ v 20 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 2 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d13544 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 508 ∨ ¬ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d13545 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 22 ∨ v 35 ∨ ¬ v 102 ∨ v 544 ∨ v 612 ∨ v 547 ∨ v 443 ∨ v 444 ∨ v 548 ∨ v 543 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u11x11 (d11753 v h) (neg2 b317) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)

theorem d13546 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 35 ∨ ¬ v 102 ∨ v 544 ∨ v 612 ∨ v 547 ∨ v 540 ∨ v 443 ∨ v 444 ∨ v 548 ∨ v 543 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 539 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b445 : v 445 := u16x0 (d13545 v h) b22 b35 (neg2 b102) b544 b612 b547 b443 b444 b548 b543 (neg2 b3) b19 (neg2 b17) (neg2 b85) (neg2 b86)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d11724 v h) (neg2 b365) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)

theorem d13547 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 38 ∨ v 35 ∨ ¬ v 102 ∨ v 612 ∨ v 547 ∨ v 548 ∨ v 19 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u5x5 (d10272 v h) b38 (neg2 b305) b614 b612 (neg2 b102)

theorem d13548 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 102 ∨ v 544 ∨ v 612 ∨ v 547 ∨ v 540 ∨ v 443 ∨ v 444 ∨ v 548 ∨ v 543 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 539 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b22 : v 22 := u20x0 (d13546 v h) b35 (neg2 b102) b544 b612 b547 b540 b443 b444 b548 b543 (neg2 b3) b19 (neg2 b17) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b335 : ¬ v 335 := u9x0 (d13547 v h) b38 b35 (neg2 b102) b612 b547 b548 b19 (neg2 b86)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d13549 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 544 ∨ v 612 ∨ ¬ v 378 ∨ v 7 ∨ v 443 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b34 : ¬ v 34 := u20x0 (d13548 v h) (neg2 b102) b544 b612 b547 b540 b443 b444 b548 b543 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b84)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d11724 v h) (neg2 b365) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)

theorem d13550 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 81 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 57 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 257 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  exact u16x16 (d13397 v h) b81 (neg2 b17) (neg2 b18) (neg2 b5) (neg2 b6) b257 (neg2 b3) b252 (neg2 b2) b259 b254 b249 (neg2 b73) (neg2 b72) (neg2 b57) b247

theorem d13551 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b544 : v 544 := u9x1 (d13549 v h) (neg2 b102) b612 (neg2 b378) b7 b443 b20 b173 (neg2 b69)
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d13552 (v : Nat → Prop) (h : Inputs v) : v 547 ∨ ¬ v 34 ∨ v 544 ∨ v 508 ∨ ¬ v 102 ∨ v 540 ∨ v 443 ∨ v 21 ∨ v 20 ∨ ¬ v 62 ∨ v 543 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 539 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : ¬ v 547 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b575 : v 575 := u12x4 (d13453 v h) b20 b547 b508 b443 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b612 : v 612 := u20x3 (d13548 v h) (neg2 b34) (neg2 b102) b544 b547 b540 b443 b444 b548 b543 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b84)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  exact u2x2 h.g26.c2275 b377 b61

theorem d13553 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 94 ∨ v 544 ∨ v 508 ∨ v 7 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : ¬ v 378 := u6x0 (d13551 v h) b7 b21 b20 b173 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b27 : v 27 := u12x11 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b547 : v 547 := u22x0 (d13552 v h) (neg2 b34) b544 b508 (neg2 b102) b540 b443 b21 b20 (neg2 b62) b543 b507 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b84)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d13554 (v : Nat → Prop) (h : Inputs v) : v 547 ∨ v 508 ∨ v 443 ∨ v 21 ∨ v 20 ∨ ¬ v 62 ∨ v 507 ∨ v 19 ∨ ¬ v 86 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : ¬ v 547 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b575 : v 575 := u12x4 (d13453 v h) b20 b547 b508 b443 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d13555 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 544 ∨ v 508 ∨ v 7 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b547 : v 547 := u10x0 (d13554 v h) b508 b443 b21 b20 (neg2 b62) b507 b19 (neg2 b86) (neg2 b376)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b378 : ¬ v 378 := u6x0 (d13551 v h) b7 b21 b20 b173 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b34 : ¬ v 34 := u9x0 (d13553 v h) (neg2 b94) b544 b508 b7 b21 b20 b173 (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u11x11 (d13509 v h) b26 b334 b286 (neg2 b380) (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)

theorem d13556 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 7 ∨ v 20 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 2 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d13557 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 7 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b547 : v 547 := u10x0 (d13554 v h) b508 b443 b21 b20 (neg2 b62) b507 b19 (neg2 b86) (neg2 b376)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b379 : ¬ v 379 := u3x1 h.g32.c2756 (neg2 b547) b21
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  exact u8x8 (d13555 v h) (neg2 b94) b544 b508 b7 b21 b20 b173 (neg2 b69)

theorem d13558 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 544 ∨ v 612 ∨ ¬ v 508 ∨ ¬ v 102 ∨ v 540 ∨ v 443 ∨ v 444 ∨ v 548 ∨ v 543 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 539 ∨ ¬ v 5 ∨ ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b547 : v 547 := u20x4 (d13548 v h) (neg2 b34) (neg2 b102) b544 b612 b540 b443 b444 b548 b543 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  exact u2x2 h.g26.c2275 b377 b61

theorem d13559 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 29 ∨ ¬ v 94 ∨ ¬ v 102 ∨ v 378 ∨ v 443 ∨ v 444 ∨ v 336 ∨ v 288 ∨ v 252 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 86 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b27 : v 27 := u12x11 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d13562 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 7 ∨ v 20 ∨ ¬ v 73 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 2 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d13563 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 101 ∨ ¬ v 94 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 444 ∨ v 336 ∨ v 288 ∨ v 19 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  exact u12x12 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b19 b27

theorem d13564 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b378 : ¬ v 378 := u6x0 (d13551 v h) b7 b21 b20 b173 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b508 : v 508 := u6x0 (d13557 v h) b7 b21 b20 b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b35 : v 35 := u15x0 (d13559 v h) (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b101 : v 101 := u10x0 (d13562 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b27 : v 27 := u11x0 (d13563 v h) (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13565 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : v 547 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b7 : v 7 := u5x0 (d13564 v h) b21 b20 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g31.c2749 (neg2 b547)
  have b378 : ¬ v 378 := u3x1 h.g31.c2755 (neg2 b547) b20
  have b379 : ¬ v 379 := u3x1 h.g32.c2756 (neg2 b547) b21
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b35 : ¬ v 35 := u18x0 (d13492 v h) b229 (neg2 b7) (neg2 b75) (neg2 b73) (neg2 b72) b81 b80 b21 b227 (neg2 b3) b217 (neg2 b17) b207 b257 (neg2 b6) (neg2 b5) b206
  exact u15x15 (d13559 v h) b35 (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247

theorem d13566 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b7 : v 7 := u5x0 (d13564 v h) b21 b20 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b547 : ¬ v 547 := u5x0 (d13565 v h) b21 b20 b173 (neg2 b69)
  have b508 : v 508 := u10x1 (d13554 v h) b547 b443 b21 b20 (neg2 b62) b507 b19 (neg2 b86) (neg2 b376)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b378 : v 378 := u15x4 (d13559 v h) b35 (neg2 b29) (neg2 b94) (neg2 b102) b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d13567 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 7 ∨ ¬ v 21 ∨ v 20 ∨ ¬ v 476 ∨ v 262 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b101 : v 101 := u10x0 (d13562 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : v 580 := u8x0 (d7648 v h) b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d13568 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 508 ∨ v 540 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b299 : ¬ v 299 := u9x5 (d12498 v h) (neg2 b21) (neg2 b379) b59 b540 (neg2 b17) (neg2 b2) (neg2 b18) (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u8x8 (d11484 v h) (neg2 b347) b10 b9 (neg2 b379) b413 (neg2 b137) b373 (neg2 b69)

theorem d13569 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 508 ∨ v 540 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b544 : ¬ v 544 := u6x0 (d13568 v h) b508 b540 (neg2 b21) b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b299 : ¬ v 299 := u9x5 (d12498 v h) (neg2 b21) (neg2 b379) b59 b540 (neg2 b17) (neg2 b2) (neg2 b18) (neg2 b84)
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d13570 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 7 ∨ v 443 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b21 : v 21 := u4x0 (d13566 v h) b20 b173 (neg2 b69)
  have b612 : ¬ v 612 := u12x0 (d13567 v h) b7 (neg2 b21) b20 (neg2 b476) b262 (neg2 b17) (neg2 b18) b222 (neg2 b2) b1 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b101 : v 101 := u10x0 (d13562 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b544 : ¬ v 544 := u6x0 (d13568 v h) b508 b540 (neg2 b21) b173 (neg2 b69)
  have b379 : ¬ v 379 := u6x0 (d13569 v h) b508 b540 (neg2 b21) b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b27 : v 27 := u11x0 (d13563 v h) (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b378 : ¬ v 378 := u9x3 (d13549 v h) (neg2 b102) b544 b612 b7 b443 b20 b173 (neg2 b69)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b35 : v 35 := u15x0 (d13559 v h) (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13571 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 443 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b21 : v 21 := u4x0 (d13566 v h) b20 b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b101 : v 101 := u10x0 (d13562 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b612 : ¬ v 612 := u12x0 (d13567 v h) b7 (neg2 b21) b20 (neg2 b476) b262 (neg2 b17) (neg2 b18) b222 (neg2 b2) b1 (neg2 b84)
  have b508 : v 508 := u6x0 (d13570 v h) b7 b443 b20 b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b34 : ¬ v 34 := u20x0 (d13558 v h) b544 b612 (neg2 b508) (neg2 b102) b540 b443 b444 b548 b543 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b2) (neg2 b84)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b378 : ¬ v 378 := u9x3 (d13549 v h) (neg2 b102) b544 b612 b7 b443 b20 b173 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b35 : v 35 := u15x0 (d13559 v h) (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b27 : v 27 := u11x0 (d13563 v h) (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13572 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 508 ∨ v 8 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b347 : ¬ v 347 := u9x0 (d13386 v h) (neg2 b379) b10 b9 b373 b544 b4 (neg2 b137) (neg2 b69)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d13573 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 63 ∨ v 508 ∨ v 8 ∨ v 10 ∨ ¬ v 62 ∨ v 543 ∨ v 507 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13574 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 443 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b7 : v 7 := u5x0 (d13571 v h) b443 b20 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b21 : v 21 := u4x0 (d13566 v h) b20 b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b379 : ¬ v 379 := u6x0 (d13572 v h) b508 b8 (neg2 b21) b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b411 : v 411 := u10x0 (d13573 v h) (neg2 b63) b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b36 : v 36 := u5x0 (d11656 v h) b20 (neg2 b75) (neg2 b95) b206
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b35 : v 35 := u15x0 (d13559 v h) (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d13575 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b21 : v 21 := u4x0 (d13566 v h) b20 b173 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b7 : v 7 := u5x0 (d13571 v h) b443 b20 b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b508 : v 508 := u5x0 (d13574 v h) b443 b20 b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b378 : v 378 := u15x4 (d13559 v h) b35 (neg2 b29) (neg2 b94) (neg2 b102) b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b22 : v 22 := u20x0 (d13546 v h) b35 (neg2 b102) b544 b612 b547 b540 b443 b444 b548 b543 (neg2 b3) b19 (neg2 b17) (neg2 b6) (neg2 b85) b539 (neg2 b5) (neg2 b86) (neg2 b84)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u14x14 (d11790 v h) (neg2 b413) b612 b544 b12 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)

theorem d13576 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u4x0 (d13566 v h) b20 b173 (neg2 b69)
  have b443 : v 443 := u4x0 (d13575 v h) b20 b173 (neg2 b69)
  have b374 : ¬ v 374 := u4x2 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b443)
  have b375 : ¬ v 375 := u4x2 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b443)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d13577 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 63 ∨ ¬ v 102 ∨ ¬ v 378 ∨ v 508 ∨ v 540 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 62 ∨ v 507 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 85 ∨ v 373 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b33 : v 33 := u7x1 (d13534 v h) b63 b9 b540 b373 b1 (neg2 b84)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u12x12 (d12964 v h) (neg2 b378) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)

theorem d13578 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 102 ∨ ¬ v 378 ∨ v 508 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u17x0 (d13577 v h) b63 (neg2 b102) (neg2 b378) b508 b540 b8 (neg2 b20) (neg2 b62) b507 b4 (neg2 b17) (neg2 b18) (neg2 b85) b373 b1 (neg2 b84)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d13579 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 411 ∨ v 444 ∨ v 508 ∨ v 443 ∨ v 21 ∨ v 8 ∨ ¬ v 476 ∨ v 543 ∨ v 507 ∨ v 4 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : v 10 := u10x4 (d13573 v h) b411 (neg2 b63) b508 b8 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d13580 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 508 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d12653 v h) b373 (neg2 b172) (neg2 b378) b7 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b63 : ¬ v 63 := u15x0 (d13579 v h) b411 b444 b508 b443 b21 b8 (neg2 b476) b543 b507 b4 b19 (neg2 b6) (neg2 b85) (neg2 b86)
  have b102 : ¬ v 102 := u6x1 (d13578 v h) b63 (neg2 b378) b508 b173 (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  exact u11x11 (d13518 v h) b21 b443 b33 b34 b63 b444 b19 (neg2 b17) (neg2 b18) (neg2 b86) (neg2 b376)

theorem d13581 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  exact u5x5 (d13522 v h) (neg2 b444) b21 b374 b173 (neg2 b69)

theorem d13582 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 63 ∨ ¬ v 102 ∨ v 508 ∨ v 444 ∨ v 443 ∨ v 21 ∨ v 540 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 86 ∨ v 373 ∨ ¬ v 2 ∨ v 1 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b33 : v 33 := u7x1 (d13534 v h) b63 b9 b540 b373 b1 (neg2 b84)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b347 : ¬ v 347 := u12x0 (d13462 v h) b37 b35 b34 b444 b443 b21 (neg2 b102) b19 (neg2 b5) (neg2 b86) (neg2 b2)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d13583 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 508 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b378 : ¬ v 378 := u5x0 (d13580 v h) b508 b21 b173 (neg2 b69)
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b444 : ¬ v 444 := u4x0 (d13581 v h) b21 b173 (neg2 b69)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : ¬ v 10 := u19x0 (d13582 v h) b63 (neg2 b102) b508 b444 b443 b21 b540 b507 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b5) (neg2 b86) b373 (neg2 b2) b1 (neg2 b84)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d13584 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 576 ∨ v 548 ∨ v 508 ∨ v 444 ∨ v 443 ∨ v 21 ∨ ¬ v 75 ∨ v 507 ∨ v 19 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d13585 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : ¬ v 444 := u4x0 (d13581 v h) b21 b173 (neg2 b69)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b378 : ¬ v 378 := u5x0 (d13580 v h) b508 b21 b173 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b102 : v 102 := u11x0 (d13536 v h) b378 (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b63 : v 63 := u5x0 (d13583 v h) b508 b21 b173 (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b411 : v 411 := u15x1 (d13579 v h) (neg2 b63) b444 b508 b443 b21 b8 (neg2 b476) b543 b507 b4 b19 (neg2 b6) (neg2 b85) (neg2 b86)
  have b377 : ¬ v 377 := u11x0 (d13584 v h) b576 b548 b508 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b299 : ¬ v 299 := u13x5 (d11697 v h) (neg2 b411) b443 b10 b21 b8 b4 (neg2 b2) (neg2 b18) (neg2 b86) (neg2 b137) (neg2 b69) b19
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d13586 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 378 ∨ ¬ v 508 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d13587 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 508 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b414 : v 414 := u5x0 (d13586 v h) (neg2 b378) (neg2 b508) b173 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d13589 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 355 ∨ v 307 ∨ v 58 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 544 ∨ ¬ v 20 ∨ v 354 ∨ v 306 ∨ ¬ v 75 ∨ v 543 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  exact u15x15 (d13531 v h) (neg2 b36) b11 (neg2 b22) (neg2 b102) b355 b307 b544 b354 b306 (neg2 b75) b58 (neg2 b20) b543 (neg2 b17) (neg2 b85)

theorem d13590 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 414 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : v 508 := u4x0 (d13585 v h) b21 b173 (neg2 b69)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b378 : ¬ v 378 := u4x0 (d13587 v h) (neg2 b508) b173 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b22 : ¬ v 22 := u16x0 (d13589 v h) b355 b307 b58 (neg2 b102) (neg2 b36) b544 (neg2 b20) b354 b306 (neg2 b75) b543 (neg2 b17) (neg2 b18) (neg2 b85) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b444 : ¬ v 444 := u4x0 (d13581 v h) b21 b173 (neg2 b69)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b382 : ¬ v 382 := u4x1 (d12819 v h) (neg2 b411) (neg2 b24) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  exact u2x2 h.g37.c3247 b382 b66

theorem d13591 (v : Nat → Prop) (h : Inputs v) : v 547 ∨ v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : ¬ v 547 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : v 508 := u4x0 (d13585 v h) b21 b173 (neg2 b69)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b378 : ¬ v 378 := u4x0 (d13587 v h) (neg2 b508) b173 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b22 : ¬ v 22 := u16x0 (d13589 v h) b355 b307 b58 (neg2 b102) (neg2 b36) b544 (neg2 b20) b354 b306 (neg2 b75) b543 (neg2 b17) (neg2 b18) (neg2 b85) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b444 : ¬ v 444 := u4x0 (d13581 v h) b21 b173 (neg2 b69)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b546 : ¬ v 546 := u5x0 (d13590 v h) b414 b21 b173 (neg2 b69)
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : v 24 := u5x0 (d10349 v h) (neg2 b365) b445 b443 b444
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b382 : ¬ v 382 := u4x1 (d12819 v h) (neg2 b411) (neg2 b24) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  exact u2x2 h.g37.c3247 b382 b66

theorem d13592 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 8 ∨ v 7 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 80 ∨ v 217 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d13593 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b94 : v 94 := u10x0 (d13592 v h) b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b508 : v 508 := u4x0 (d13585 v h) b21 b173 (neg2 b69)
  have b547 : v 547 := u4x0 (d13591 v h) b21 b173 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  have b82 : ¬ v 82 := u2x1 h.g31.c2750 (neg2 b547)
  have b83 : ¬ v 83 := u2x1 h.g31.c2751 (neg2 b547)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b26 : v 26 := u11x0 (d13509 v h) b334 b286 (neg2 b380) (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d13594 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b21 : v 21 := u3x0 (d13593 v h) b173 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b379 : ¬ v 379 := u6x0 (d13572 v h) b508 b8 (neg2 b21) b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b411 : v 411 := u10x0 (d13573 v h) (neg2 b63) b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b37 : ¬ v 37 := u8x1 (d11655 v h) (neg2 b20) (neg2 b95) b206 (neg2 b85) (neg2 b3) (neg2 b17) (neg2 b21)
  have b299 : ¬ v 299 := u7x4 (d11739 v h) b37 (neg2 b95) (neg2 b102) b301 b89 b300
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d13595 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 8 ∨ v 7 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 80 ∨ v 217 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d13596 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 101 ∨ v 444 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 378 ∨ ¬ v 94 ∨ v 336 ∨ v 288 ∨ v 252 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 86 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b35 : v 35 := u15x0 (d13559 v h) (neg2 b29) (neg2 b94) (neg2 b102) b378 b443 b444 b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b27 : v 27 := u11x0 (d13563 v h) (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d13597 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b1 : ¬ v 1 := u3x2 (d11147 v h) b173 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b476 : v 476 := u3x0 (d13539 v h) b173 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b20 : v 20 := u3x0 (d13576 v h) b173 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b94 : v 94 := u10x0 (d13592 v h) b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b21 : v 21 := u3x0 (d13593 v h) b173 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b508 : v 508 := u3x0 (d13594 v h) b173 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b378 : ¬ v 378 := u4x0 (d13587 v h) (neg2 b508) b173 (neg2 b69)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b102 : v 102 := u14x0 (d13550 v h) b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b95 : v 95 := u8x0 (d13532 v h) b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b299 : ¬ v 299 := u7x4 (d11739 v h) b37 (neg2 b95) (neg2 b102) b301 b89 b300
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b380 : ¬ v 380 := u11x3 (d13509 v h) b26 b334 b286 (neg2 b94) b331 b283 b330 b282 b173 (neg2 b69)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b22 : ¬ v 22 := u16x0 (d13589 v h) b355 b307 b58 (neg2 b102) (neg2 b36) b544 (neg2 b20) b354 b306 (neg2 b75) b543 (neg2 b17) (neg2 b18) (neg2 b85) (neg2 b2)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b444 : ¬ v 444 := u3x0 h.g26.c2305 (neg2 b64) b22
  have b379 : ¬ v 379 := u5x1 (d9912 v h) b60 b10 b430 b429
  have b101 : v 101 := u10x0 (d13595 v h) b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b443 : v 443 := u17x0 (d13596 v h) (neg2 b101) b444 (neg2 b30) (neg2 b38) (neg2 b102) (neg2 b29) b378 (neg2 b94) b336 b288 b252 b19 (neg2 b6) (neg2 b5) (neg2 b86) b247
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b39 : v 39 := u5x2 (d9995 v h) (neg2 b65) b379 b534 b533
  exact u5x5 (d4324 v h) (neg2 b476) (neg2 b64) (neg2 b38) (neg2 b39) (neg2 b65)

theorem d13598 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 7 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b373 : v 373 := u6x3 (d12877 v h) (neg2 b444) b20 b7 (neg2 b172) (neg2 b69)
  have b411 : v 411 := u5x1 (d13485 v h) (neg2 b444) (neg2 b137) (neg2 b172) b60
  exact u4x4 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373) (neg2 b411)

theorem d13599 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 62 ∨ v 443 ∨ ¬ v 2 ∨ v 1 ∨ v 19 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d13598 v h) b7 (neg2 b172) (neg2 b137) b20 (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g32.c2766 (neg2 b548) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d13600 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 137 ∨ v 62 ∨ v 443 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b7 : v 7 := u11x0 (d13599 v h) (neg2 b172) (neg2 b137) b62 b443 (neg2 b2) b1 b19 (neg2 b18) b20 (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u5x0 (d13485 v h) b411 (neg2 b137) (neg2 b172) b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g32.c2766 (neg2 b548) (neg2 b65)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d13601 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 548 ∨ v 576 ∨ v 294 ∨ v 63 ∨ ¬ v 86 ∨ v 7 ∨ v 62 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b550 : v 550 := u6x5 (d10146 v h) (neg2 b293) b20 (neg2 b86) b548 b547
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b34 : v 34 := u7x3 (d13506 v h) b347 b33 b63 (neg2 b17) (neg2 b18) (neg2 b376)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b402 : ¬ v 402 := u2x0 h.g24.c2124 (neg2 b353)
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b59 : ¬ v 59 := u15x0 (d12775 v h) b33 (neg2 b34) (neg2 b359) b576 b1 (neg2 b477) b539 b575 b7 (neg2 b509) (neg2 b2) (neg2 b93) (neg2 b102) (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2120 (neg2 b401) b275

theorem d13602 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 86 ∨ v 7 ∨ v 62 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b8 : ¬ v 8 := u17x0 (d13601 v h) b548 b576 b294 b63 (neg2 b86) b7 b62 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : v 373 := u8x4 (d6460 v h) b11 b548 b475 b20 (neg2 b86) b62 b7
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d13603 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 7 ∨ v 62 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u15x0 (d13602 v h) (neg2 b86) b7 b62 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b548 : v 548 := u9x0 (d6282 v h) b444 b475 (neg2 b86) b547 b443 b20 b476 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b23 : v 23 := u3x2 h.g32.c2766 (neg2 b548) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d13604 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 63 ∨ ¬ v 444 ∨ v 192 ∨ v 7 ∨ v 172 ∨ v 222 ∨ v 62 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  have b80 : ¬ v 80 := u3x1 h.g16.c1444 (neg2 b295) b28
  have b81 : ¬ v 81 := u10x0 (d11709 v h) (neg2 b61) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  exact u11x11 (d13542 v h) (neg2 b193) b9 b81 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b247

theorem d13606 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 373 ∨ v 8 ∨ v 576 ∨ v 294 ∨ v 7 ∨ ¬ v 137 ∨ ¬ v 378 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b414 : v 414 := u7x0 (d12913 v h) b413 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d7728 v h) (neg2 b359) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)

theorem d13607 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 192 ∨ v 7 ∨ v 172 ∨ ¬ v 137 ∨ v 62 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b8 : ¬ v 8 := u16x0 (d13604 v h) b63 (neg2 b444) b192 b7 b172 b222 b62 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b293 : ¬ v 293 := u12x0 (d13606 v h) b373 b8 b576 b294 b7 (neg2 b137) (neg2 b378) b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b374 : v 374 := u9x3 (d13272 v h) b8 (neg2 b341) b373 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b413 : v 413 := u7x1 (d12913 v h) b414 (neg2 b378) b7 b373 (neg2 b137) (neg2 b69)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d13608 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 65 ∨ v 7 ∨ v 62 ∨ v 1 ∨ v 475 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d13609 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 137 ∨ v 62 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b172 : ¬ v 172 := u13x0 (d13600 v h) (neg2 b137) b62 b443 (neg2 b85) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u15x0 (d13603 v h) b7 b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b444 : ¬ v 444 := u16x0 (d13607 v h) b192 b7 b172 (neg2 b137) b62 (neg2 b85) b21 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b8 : v 8 := u8x1 (d13505 v h) b544 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b445 : ¬ v 445 := u14x0 (d13456 v h) b288 b63 b291 b292 b33 b21 b89 (neg2 b3) (neg2 b17) (neg2 b18) (neg2 b6) (neg2 b5) (neg2 b2)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u7x7 (d13506 v h) b347 b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d13611 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 377 ∨ v 63 ∨ v 35 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d13613 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 63 ∨ v 300 ∨ v 35 ∨ v 34 ∨ v 89 ∨ v 303 ∨ ¬ v 2 ∨ v 508 ∨ v 304 ∨ v 507 ∨ ¬ v 5 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b377 : ¬ v 377 := u8x1 (d13611 v h) b347 b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : v 301 := u6x2 (d10035 v h) b89 (neg2 b299) b300 b303 b304
  exact u2x2 h.g17.c1484 (neg2 b301) b82

theorem d13614 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 64 ∨ v 8 ∨ ¬ v 7 ∨ v 89 ∨ ¬ v 137 ∨ v 62 ∨ v 443 ∨ v 21 ∨ ¬ v 2 ∨ v 19 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b347 : v 347 := u13x0 (d13613 v h) b63 b300 b35 b34 b89 b303 (neg2 b2) b508 b304 b507 (neg2 b5) (neg2 b376)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b374 : v 374 := u9x3 (d13272 v h) b8 (neg2 b341) b373 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b13 : ¬ v 13 := u12x0 (d12759 v h) (neg2 b444) b578 b614 b612 (neg2 b7) b575 (neg2 b36) (neg2 b2) (neg2 b93) (neg2 b18) (neg2 b102)
  exact u3x3 h.g23.c2062 (neg2 b374) (neg2 b311) b13

theorem d13615 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 62 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b7 : v 7 := u15x0 (d13609 v h) (neg2 b137) b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b288 : ¬ v 288 := u2x0 h.g16.c1385 (neg2 b64)
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b444 : ¬ v 444 := u16x0 (d13614 v h) (neg2 b64) b8 (neg2 b7) b89 (neg2 b137) b62 b443 b21 (neg2 b2) b19 b508 (neg2 b18) b20 (neg2 b5) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b81 : v 81 := u12x10 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 (neg2 b65)
  have b347 : v 347 := u13x0 (d13613 v h) b63 b300 b35 b34 b89 b303 (neg2 b2) b508 b304 b507 (neg2 b5) (neg2 b376)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13616 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 138 ∨ ¬ v 378 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b8 : v 8 := u3x2 h.g24.c2168 (neg2 b411) (neg2 b378)
  have b10 : v 10 := u3x2 h.g24.c2169 (neg2 b411) (neg2 b379)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d13617 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 62 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b137 : ¬ v 137 := u14x0 (d13615 v h) b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u13x0 (d13616 v h) (neg2 b138) (neg2 b378) b21 (neg2 b2) (neg2 b3) (neg2 b18) (neg2 b29) (neg2 b36) b20 (neg2 b5) (neg2 b6) b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u15x0 (d13603 v h) b7 b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b8 : v 8 := u8x1 (d13505 v h) b544 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b347 : ¬ v 347 := u7x5 (d12746 v h) b9 (neg2 b379) (neg2 b293) b7 b1 (neg2 b84)
  exact u8x8 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)

theorem d13618 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b137 : ¬ v 137 := u14x0 (d13615 v h) b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b444 : ¬ v 444 := u13x0 (d13616 v h) (neg2 b138) (neg2 b378) b21 (neg2 b2) (neg2 b3) (neg2 b18) (neg2 b29) (neg2 b36) b20 (neg2 b5) (neg2 b6) b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : v 7 := u14x0 (d13617 v h) b62 b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  exact u5x5 (d10191 v h) b311 b574 b572 b571 (neg2 b92)

theorem d13619 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 7 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  exact u10x10 (d10540 v h) b7 b280 (neg2 b81) (neg2 b62) b1 b70 b328 b279 b33 b327

theorem d13620 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b137 : ¬ v 137 := u13x0 (d13619 v h) b7 b80 (neg2 b62) (neg2 b85) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b8 : v 8 := u10x1 (d13592 v h) b94 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b222 : v 222 := u10x7 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) (neg2 b2) b212
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d13621 (v : Nat → Prop) (h : Inputs v) : v 222 ∨ v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : ¬ v 222 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : v 62 := u13x0 (d13618 v h) b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b7 : v 7 := u12x0 (d13620 v h) b80 (neg2 b62) (neg2 b85) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u10x0 (d13491 v h) b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b378 : v 378 := u8x3 (d13532 v h) b95 b10 b9 b252 (neg2 b6) (neg2 b5) b247
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b63 : ¬ v 63 := u10x1 (d13573 v h) b411 b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  exact u8x8 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)

theorem d13622 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b62 : v 62 := u13x0 (d13618 v h) b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b7 : v 7 := u12x0 (d13620 v h) b80 (neg2 b62) (neg2 b85) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b222 : v 222 := u13x0 (d13621 v h) b443 (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b63 : ¬ v 63 := u10x1 (d13573 v h) b411 b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  exact u8x8 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)

theorem d13623 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 95 ∨ v 378 ∨ v 252 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  exact u8x8 (d13532 v h) b95 b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247

theorem d13624 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b443 : v 443 := u12x0 (d13622 v h) (neg2 b85) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b7 : v 7 := u12x0 (d13620 v h) b80 (neg2 b62) (neg2 b85) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b222 : v 222 := u10x9 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b33 : ¬ v 33 := u10x7 (d12050 v h) b86 b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 b194 b189
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d13625 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 192 ∨ ¬ v 13 ∨ ¬ v 75 ∨ v 63 ∨ v 79 ∨ ¬ v 377 ∨ v 444 ∨ v 443 ∨ v 21 ∨ ¬ v 2 ∨ v 194 ∨ ¬ v 5 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d13626 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 62 ∨ ¬ v 138 ∨ v 157 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b444 : ¬ v 444 := u13x0 (d13616 v h) (neg2 b138) (neg2 b378) b21 (neg2 b2) (neg2 b3) (neg2 b18) (neg2 b29) (neg2 b36) b20 (neg2 b5) (neg2 b6) b60
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b35 : v 35 := u14x0 (d13625 v h) b192 (neg2 b13) (neg2 b75) b63 b79 (neg2 b377) b444 b443 b21 (neg2 b2) b194 (neg2 b5) (neg2 b376)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b81 : ¬ v 81 := u6x0 (d9821 v h) (neg2 b75) b158 b159 b157 b34
  exact u12x12 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)

theorem d13627 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 138 ∨ v 157 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u13x0 (d13616 v h) (neg2 b138) (neg2 b378) b21 (neg2 b2) (neg2 b3) (neg2 b18) (neg2 b29) (neg2 b36) b20 (neg2 b5) (neg2 b6) b60
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b13 : ¬ v 13 := u13x0 (d13626 v h) b62 (neg2 b138) b157 b21 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : v 7 := u7x2 (d13608 v h) b13 (neg2 b65) b62 b1 b475 (neg2 b84)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d13628 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 138 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b222 : v 222 := u10x7 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) (neg2 b2) b212
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d13629 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 35 ∨ v 443 ∨ ¬ v 62 ∨ v 21 ∨ v 19 ∨ v 508 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : v 575 := u8x2 (d9531 v h) b20 (neg2 b93) b476 b475 b19 (neg2 b62) b443
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  exact u5x5 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509) (neg2 b102)

theorem d13630 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 443 ∨ v 444 ∨ v 548 ∨ v 576 ∨ ¬ v 75 ∨ v 21 ∨ v 19 ∨ v 508 ∨ v 507 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b347 : ¬ v 347 := u10x0 (d13452 v h) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d13631 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u11x0 (d13624 v h) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b62 : v 62 := u12x0 (d13627 v h) (neg2 b138) b157 b21 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b7 : v 7 := u12x0 (d13628 v h) b80 (neg2 b62) (neg2 b138) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b378 : ¬ v 378 := u12x0 (d13630 v h) b443 b444 b548 b576 (neg2 b75) b21 b19 b508 b507 b20 (neg2 b93)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  exact u10x10 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222

theorem d13632 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 13 ∨ v 349 ∨ v 575 ∨ v 313 ∨ ¬ v 7 ∨ v 576 ∨ v 348 ∨ v 312 ∨ v 21 ∨ v 208 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b316 : v 316 := u6x2 (d10050 v h) b13 (neg2 b84) b312 b313 (neg2 b311)
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b37 : ¬ v 37 := u7x1 (d12386 v h) (neg2 b103) b208 b207 (neg2 b36) b242 (neg2 b69)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  exact u7x7 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b351 b348

theorem d13633 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 94 ∨ v 8 ∨ v 80 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  exact u10x10 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222

theorem d13634 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b85 : ¬ v 85 := u11x0 (d13624 v h) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b62 : v 62 := u12x0 (d13627 v h) (neg2 b138) b157 b21 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b443 : v 443 := u11x0 (d13631 v h) b21 (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b7 : v 7 := u12x0 (d13628 v h) b80 (neg2 b62) (neg2 b138) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b347 : ¬ v 347 := u12x0 (d13632 v h) b13 b349 b575 b313 (neg2 b7) b576 b348 b312 b21 b208 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b364 : v 364 := u6x2 (d10106 v h) b13 (neg2 b84) (neg2 b359) b361 b360
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d13635 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 21 ∨ v 19 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : v 444 := u9x1 (d13502 v h) (neg2 b29) b62 b443 (neg2 b21) b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b341 : ¬ v 341 := u3x1 h.g35.c3077 (neg2 b578) b20
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13636 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u12x3 (d13620 v h) b7 b80 (neg2 b62) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u12x3 (d13628 v h) b7 b80 (neg2 b62) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d13637 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 62 ∨ v 87 ∨ v 26 ∨ v 9 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b7 : v 7 := u11x0 (d13636 v h) b80 (neg2 b62) (neg2 b69) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  have b335 : ¬ v 335 := u6x3 (d10077 v h) b90 b340 b337 b339 b336
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d13638 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b21 : v 21 := u10x0 (d13634 v h) (neg2 b2) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b62 : v 62 := u7x0 (d13635 v h) (neg2 b21) b19 (neg2 b18) b20 (neg2 b17) (neg2 b69)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b443 : v 443 := u13x0 (d13637 v h) (neg2 b62) b87 b26 b9 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b7 : v 7 := u11x0 (d13636 v h) b80 (neg2 b62) (neg2 b69) (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17)
  have b193 : ¬ v 193 := u11x0 (d13542 v h) b9 b81 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b247
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b252 : v 252 := u8x4 (d13532 v h) b95 b10 b9 b378 (neg2 b6) (neg2 b5) b247
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d13639 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 378 ∨ v 21 ∨ ¬ v 138 ∨ ¬ v 3 ∨ v 508 ∨ v 208 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b8 : v 8 := u3x2 h.g24.c2168 (neg2 b411) (neg2 b378)
  have b10 : v 10 := u3x2 h.g24.c2169 (neg2 b411) (neg2 b379)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b347 : ¬ v 347 := u12x1 (d13116 v h) (neg2 b10) b9 (neg2 b8) b349 (neg2 b36) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b102) b348 (neg2 b84)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d13642 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 411 ∨ v 7 ∨ v 444 ∨ v 476 ∨ ¬ v 378 ∨ v 21 ∨ v 2 ∨ v 1 ∨ v 19 ∨ v 539 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b540 : v 540 := u6x3 (d10130 v h) (neg2 b281) b2 b542 b539 (neg2 b84)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d13643 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ v 444 ∨ v 476 ∨ ¬ v 378 ∨ v 21 ∨ v 2 ∨ v 1 ∨ v 19 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b347 : ¬ v 347 := u13x0 (d13642 v h) b411 b7 b444 b476 (neg2 b378) b21 b2 b1 b19 b539 b20 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b373 : v 373 := u8x3 (d12839 v h) b7 b375 (neg2 b293) b298 b297 b294 (neg2 b84)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d13644 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 444 ∨ v 62 ∨ v 21 ∨ v 2 ∨ v 1 ∨ v 19 ∨ ¬ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u13x0 (d13643 v h) b7 b444 b476 (neg2 b378) b21 b2 b1 b19 b508 b539 b20 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b27 : v 27 := u11x0 (d13480 v h) b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b347 : ¬ v 347 := u13x0 (d13642 v h) b411 b7 b444 b476 (neg2 b378) b21 b2 b1 b19 b539 b20 (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d13645 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 144 ∨ ¬ v 65 ∨ v 2 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d13646 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 411 ∨ v 35 ∨ v 8 ∨ ¬ v 576 ∨ v 444 ∨ v 443 ∨ v 575 ∨ v 476 ∨ v 21 ∨ ¬ v 138 ∨ v 4 ∨ v 19 ∨ ¬ v 3 ∨ v 508 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b572 : v 572 := u6x3 (d10197 v h) (neg2 b281) b4 b574 b571 (neg2 b92)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  have b16 : v 16 := u3x2 h.g34.c3023 (neg2 b572) (neg2 b66)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d13647 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 21 ∨ v 2 ∨ v 4 ∨ ¬ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b444 : ¬ v 444 := u11x0 (d13639 v h) (neg2 b378) b21 (neg2 b138) (neg2 b3) b508 b208 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b7 : v 7 := u13x0 (d13644 v h) b444 b62 b21 b2 b1 b19 (neg2 b3) b508 b539 b20 (neg2 b6) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b544 : ¬ v 544 := u7x0 (d13645 v h) b144 (neg2 b65) b2 (neg2 b5) (neg2 b6) b142
  have b85 : ¬ v 85 := u8x6 (d13505 v h) b544 b8 (neg2 b378) b476 b475 b4 b60
  have b347 : ¬ v 347 := u18x0 (d13646 v h) b411 b35 b8 (neg2 b576) b444 b443 b575 b476 b21 (neg2 b138) b4 b19 (neg2 b3) b508 b20 (neg2 b17) (neg2 b69)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b295 : v 295 := u6x2 (d10028 v h) b89 b298 (neg2 b293) b297 b294
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b78 : ¬ v 78 := u3x1 h.g16.c1442 (neg2 b295) b8
  exact u10x10 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) b78 (neg2 b33) b159 b154

theorem d13649 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 443 ∨ v 444 ∨ v 576 ∨ v 21 ∨ v 2 ∨ v 19 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b575 : ¬ v 575 := u4x3 (d11527 v h) b2 (neg2 b287) (neg2 b376)
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d13650 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 444 ∨ v 548 ∨ v 576 ∨ v 336 ∨ v 300 ∨ ¬ v 75 ∨ v 21 ∨ v 2 ∨ v 19 ∨ ¬ v 3 ∨ v 508 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u12x0 (d13630 v h) b443 b444 b548 b576 (neg2 b75) b21 b19 b508 b507 b20 (neg2 b93)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b347 : ¬ v 347 := u8x0 (d13649 v h) b443 b444 b576 b21 b2 b19 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u7x7 (d10082 v h) b43 (neg2 b89) b340 b337 (neg2 b335) b339 b336

theorem d13651 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 476 ∨ v 540 ∨ v 7 ∨ v 575 ∨ v 301 ∨ ¬ v 411 ∨ v 78 ∨ v 80 ∨ v 576 ∨ v 300 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 21 ∨ v 2 ∨ ¬ v 3 ∨ v 508 ∨ v 539 ∨ v 208 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b27 : ¬ v 27 := u4x2 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b31)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b217 : v 217 := u10x6 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 (neg2 b6) (neg2 b5) b212
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  exact u6x6 (d10202 v h) b22 (neg2 b305) b576 b578 b575 (neg2 b93)

theorem d13652 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 62 ∨ v 21 ∨ v 2 ∨ ¬ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b443 : v 443 := u16x0 (d13650 v h) b444 b548 b576 b336 b300 (neg2 b75) b21 b2 b19 (neg2 b3) b508 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b8 : v 8 := u23x0 (d13651 v h) (neg2 b476) b540 b7 b575 b301 (neg2 b411) b78 b80 b576 b300 (neg2 b72) (neg2 b57) b21 b2 (neg2 b3) b508 b539 b208 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : ¬ v 9 := u7x3 (d12614 v h) (neg2 b5) b252 b81 (neg2 b15) (neg2 b138) (neg2 b72)
  have b347 : ¬ v 347 := u12x1 (d13116 v h) (neg2 b10) b9 (neg2 b8) b349 (neg2 b36) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b102) b348 (neg2 b84)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d13653 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 208 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b352 : v 352 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b104 : v 104 := u2x1 h.g21.c1878 (neg2 b352)
  have b37 : v 37 := u3x2 h.g21.c1883 (neg2 b352) (neg2 b102)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  exact u4x4 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d13654 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u9x0 (d13638 v h) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b21 : ¬ v 21 := u7x1 (d13635 v h) b62 b19 (neg2 b18) b20 (neg2 b17) (neg2 b69)
  exact u12x12 (d13647 v h) b62 b21 b2 b4 (neg2 b3) b508 b539 b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)

theorem d13655 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 62 ∨ v 2 ∨ ¬ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b7 : v 7 := u12x0 (d13652 v h) (neg2 b62) b21 b2 (neg2 b3) b508 b539 b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : v 443 := u16x0 (d13650 v h) b444 b548 b576 b336 b300 (neg2 b75) b21 b2 b19 (neg2 b3) b508 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b86 : ¬ v 86 := u12x0 (d6374 v h) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d13656 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 94 ∨ ¬ v 21 ∨ ¬ v 62 ∨ v 253 ∨ ¬ v 3 ∨ v 508 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b8 : v 8 := u9x2 (d13633 v h) b87 b94 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b9 : ¬ v 9 := u4x0 h.g0.c53 (neg2 b15) (neg2 b21) (neg2 b24)
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  exact u2x2 h.g29.c2532 b379 (neg2 b81)

theorem d13657 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b2 : ¬ v 2 := u9x0 (d13638 v h) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b62 : v 62 := u9x0 (d13654 v h) (neg2 b3) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b21 : v 21 := u11x0 (d13655 v h) (neg2 b62) b2 (neg2 b3) b508 b539 b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b80 : v 80 := u12x0 (d13656 v h) b94 (neg2 b21) (neg2 b62) b253 (neg2 b3) b508 b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  exact u6x6 (d10508 v h) b20 (neg2 b62) (neg2 b80) (neg2 b93) b443 b19

theorem d13658 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 138 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d13659 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 1 ∨ ¬ v 2 ∨ v 21 ∨ v 62 ∨ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b86 : ¬ v 86 := u9x3 (d6282 v h) b548 b444 b475 b547 b443 b20 b476 b19
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b35 : v 35 := u14x0 (d13625 v h) b192 (neg2 b13) (neg2 b75) b63 b79 (neg2 b377) b444 b443 b21 (neg2 b2) b194 (neg2 b5) (neg2 b376)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b343 : ¬ v 343 := u3x0 h.g20.c1814 (neg2 b78) b8
  have b295 : ¬ v 295 := u3x0 h.g16.c1442 (neg2 b78) b8
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13660 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 62 ∨ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : v 7 := u11x0 (d13659 v h) b1 (neg2 b2) b21 b62 b3 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d13661 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 8 ∨ v 7 ∨ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 539 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b540 : v 540 := u6x3 (d10130 v h) (neg2 b281) b2 b542 b539 (neg2 b84)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b4 : v 4 := u6x1 (d10197 v h) (neg2 b281) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d13662 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 508 ∨ v 539 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b347 : ¬ v 347 := u13x0 (d13661 v h) b8 b7 b19 b2 b21 b476 (neg2 b378) b3 b539 (neg2 b18) b20 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b373 : v 373 := u8x3 (d12839 v h) b7 b375 (neg2 b293) b298 b297 b294 (neg2 b84)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d13663 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 35 ∨ v 7 ∨ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b1 : v 1 := u13x8 (d13642 v h) (neg2 b347) b411 b7 b444 b476 (neg2 b378) b21 b2 b19 b539 b20 (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b13 : v 13 := u3x2 h.g23.c2054 (neg2 b373) (neg2 b65)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d13664 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 508 ∨ v 539 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b8 : v 8 := u15x0 (d13662 v h) b7 b19 b2 b21 b476 (neg2 b378) b3 b508 b539 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b347 : ¬ v 347 := u13x0 (d13663 v h) b35 b7 b19 b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b69)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b43)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  exact u2x2 h.g30.c2626 (neg2 b529) b46

theorem d13665 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 35 ∨ v 8 ∨ ¬ v 7 ∨ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ ¬ v 138 ∨ v 411 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b293 : ¬ v 293 := u8x2 (d12745 v h) b21 b19 (neg2 b347) b575 b443 b20 (neg2 b93)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  exact u6x6 (d10130 v h) (neg2 b281) b2 b542 b540 b539 (neg2 b84)

theorem d13666 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 508 ∨ v 539 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b7 : v 7 := u14x0 (d13664 v h) b19 b2 b21 b476 (neg2 b378) b3 b508 b539 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : ¬ v 347 := u15x0 (d13665 v h) b35 b8 (neg2 b7) b19 b2 b21 b476 (neg2 b378) (neg2 b138) b411 b508 b539 b20 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b9 : ¬ v 9 := u4x1 h.g1.c159 (neg2 b7) (neg2 b52) (neg2 b53)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b373 : v 373 := u5x2 (d10590 v h) b9 b375 (neg2 b299) (neg2 b379)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  exact u3x3 h.g23.c2054 (neg2 b373) (neg2 b65) b13

theorem d13667 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 7 ∨ v 1 ∨ v 2 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 539 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b540 : v 540 := u6x3 (d10130 v h) (neg2 b281) b2 b542 b539 (neg2 b84)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d13668 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 293 ∨ v 7 ∨ v 1 ∨ v 2 ∨ ¬ v 378 ∨ v 3 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d13669 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 1 ∨ ¬ v 19 ∨ v 2 ∨ v 21 ∨ v 476 ∨ ¬ v 378 ∨ v 3 ∨ v 508 ∨ v 539 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b445 : ¬ v 445 := u10x0 (d13667 v h) b7 b1 b2 b476 (neg2 b378) b3 b539 b20 (neg2 b69)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b8 : v 8 := u9x0 (d13668 v h) (neg2 b293) b7 b1 b2 (neg2 b378) b3 b539 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b72 : v 72 := u2x0 h.g8.c735 (neg2 b66)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b54 : ¬ v 54 := u4x3 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b52)
  have b466 : v 466 := u5x3 (d9940 v h) b61 (neg2 b380) b22 b465
  exact u2x2 h.g27.c2377 (neg2 b466) b54

theorem d13670 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 35 ∨ v 8 ∨ ¬ v 7 ∨ v 4 ∨ v 2 ∨ v 476 ∨ ¬ v 138 ∨ v 571 ∨ v 411 ∨ v 508 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b293 : ¬ v 293 := u3x1 h.g26.c2311 (neg2 b445) b20
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b572 : v 572 := u6x3 (d10197 v h) (neg2 b281) b4 b574 b571 (neg2 b92)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b78 : ¬ v 78 := u2x1 h.g34.c3016 (neg2 b572)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d13671 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b2 : ¬ v 2 := u9x0 (d13660 v h) b62 b3 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b19 : v 19 := u13x0 (d13666 v h) b2 b21 b476 (neg2 b378) b3 b508 b539 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b7 : v 7 := u13x0 (d13669 v h) b1 (neg2 b19) b2 b21 b476 (neg2 b378) b3 b508 b539 b20 (neg2 b6) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b445 : ¬ v 445 := u13x0 (d13670 v h) b35 b8 (neg2 b7) b4 b2 b476 (neg2 b138) b571 b411 b508 b20 (neg2 b69)
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b572 : v 572 := u6x3 (d10193 v h) b8 (neg2 b293) b574 b571 (neg2 b92)
  have b65 : v 65 := u2x1 h.g34.c3015 (neg2 b572)
  have b78 : ¬ v 78 := u2x1 h.g34.c3016 (neg2 b572)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d13672 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 331 ∨ v 283 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 62 ∨ v 333 ∨ ¬ v 138 ∨ v 411 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b222 : v 222 := u10x7 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) (neg2 b2) b212
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b281 : ¬ v 281 := u7x2 (d10016 v h) (neg2 b87) b26 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10072 v h) (neg2 b87) b26 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d13673 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 21 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u8x0 (d13671 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b378 : ¬ v 378 := u12x0 (d13630 v h) b443 b444 b548 b576 (neg2 b75) b21 b19 b508 b507 b20 (neg2 b93)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b86 : ¬ v 86 := u12x0 (d6374 v h) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b7 : v 7 := u13x0 (d13672 v h) b331 b283 b80 (neg2 b2) (neg2 b62) b333 (neg2 b138) b411 (neg2 b18) b20 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b476 : v 476 := u9x0 (d13629 v h) b35 b443 (neg2 b62) b21 b19 b508 b20 (neg2 b69)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b9 : v 9 := u11x1 (d13542 v h) (neg2 b193) b81 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b247
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b51 : ¬ v 51 := u9x0 (d11886 v h) (neg2 b9) b272 (neg2 b5) (neg2 b16) b273 (neg2 b6) b81 (neg2 b77)
  have b347 : ¬ v 347 := u12x0 (d13632 v h) b13 b349 b575 b313 (neg2 b7) b576 b348 b312 b21 b208 (neg2 b69)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b63 : v 63 := u8x2 (d13611 v h) b347 (neg2 b377) b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d13674 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 21 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u9x0 (d13673 v h) b21 b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u8x0 (d13671 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b347 : ¬ v 347 := u8x0 (d13649 v h) b443 b444 b576 b21 b2 b19 (neg2 b69)
  have b378 : ¬ v 378 := u12x0 (d13630 v h) b443 b444 b548 b576 (neg2 b75) b21 b19 b508 b507 b20 (neg2 b93)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b89 : v 89 := u6x0 (d10035 v h) (neg2 b299) b301 b300 b303 b304
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b59 : ¬ v 59 := u9x8 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 b10
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d13675 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 575 ∨ ¬ v 19 ∨ v 21 ∨ v 576 ∨ ¬ v 138 ∨ v 411 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u3x3 h.g24.c2188 (neg2 b413) (neg2 b311) b14

theorem d13676 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 540 ∨ v 373 ∨ v 7 ∨ v 1 ∨ ¬ v 19 ∨ v 21 ∨ v 576 ∨ ¬ v 138 ∨ v 411 ∨ v 508 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d13677 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 19 ∨ ¬ v 138 ∨ ¬ v 18 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d13678 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 213 ∨ v 1 ∨ ¬ v 19 ∨ v 21 ∨ ¬ v 62 ∨ v 3 ∨ v 508 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b378 : ¬ v 378 := u15x0 (d13676 v h) b540 b373 b7 b1 (neg2 b19) b21 b576 (neg2 b138) b411 b508 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  exact u6x6 (d9864 v h) b80 (neg2 b73) b224 b223 b20 b222

theorem d13679 (v : Nat → Prop) (h : Inputs v) : v 575 ∨ v 144 ∨ v 1 ∨ ¬ v 19 ∨ v 2 ∨ v 21 ∨ v 576 ∨ ¬ v 57 ∨ v 3 ∨ v 508 ∨ v 539 ∨ v 507 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : ¬ v 575 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b347 : ¬ v 347 := u9x0 (d13675 v h) b575 (neg2 b19) b21 b576 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b78 : v 78 := u6x0 (d9808 v h) (neg2 b57) b144 b143 b2 b142
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b540 : v 540 := u6x3 (d10130 v h) (neg2 b281) b2 b542 b539 (neg2 b84)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b59 : v 59 := u5x0 (d9724 v h) (neg2 b381) b406 b405 b13
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d13680 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u8x0 (d13671 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b2 : ¬ v 2 := u9x0 (d13673 v h) b21 b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b19 : v 19 := u9x0 (d13674 v h) b21 b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b7 : v 7 := u12x0 (d13678 v h) b213 b1 (neg2 b19) b21 (neg2 b62) b3 b508 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b575 : v 575 := u15x0 (d13679 v h) b144 b1 (neg2 b19) b2 b21 b576 (neg2 b57) b3 b508 b539 b507 (neg2 b5) (neg2 b6) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b86 : ¬ v 86 := u12x0 (d6374 v h) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d13681 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 24 ∨ v 80 ∨ v 222 ∨ v 217 ∨ v 94 ∨ ¬ v 21 ∨ v 348 ∨ v 300 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 444 ∨ v 443 ∨ ¬ v 138 ∨ v 508 ∨ ¬ v 18 ∨ v 352 ∨ v 304 ∨ ¬ v 102 ∨ v 507 ∨ ¬ v 36 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b37 : ¬ v 37 := u4x2 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b40)
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d13682 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 378 ∨ v 9 ∨ v 1 ∨ v 540 ∨ v 373 ∨ v 7 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d13683 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 9 ∨ v 1 ∨ v 540 ∨ v 373 ∨ v 2 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d13684 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 2 ∨ ¬ v 24 ∨ v 80 ∨ v 213 ∨ ¬ v 21 ∨ ¬ v 62 ∨ v 508 ∨ v 539 ∨ v 507 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b9 : ¬ v 9 := u4x0 h.g0.c53 (neg2 b15) (neg2 b21) (neg2 b24)
  have b299 : ¬ v 299 := u8x0 (d13683 v h) b9 b1 b540 b373 b2 b539 (neg2 b69)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d13685 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ v 4 ∨ v 572 ∨ ¬ v 92 ∨ v 571 ∨ v 411 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d13686 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b21 : v 21 := u8x0 (d13680 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b62 : v 62 := u8x0 (d13671 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b2 : ¬ v 2 := u26x0 (d13681 v h) (neg2 b24) b80 b222 b217 b94 (neg2 b21) b348 b300 (neg2 b73) (neg2 b72) (neg2 b57) b444 b443 (neg2 b138) b508 (neg2 b18) b352 b304 (neg2 b102) b507 (neg2 b36) b20 (neg2 b5) (neg2 b6) (neg2 b84)
  have b7 : v 7 := u12x0 (d13684 v h) b2 (neg2 b24) b80 b213 (neg2 b21) (neg2 b62) b508 b539 b507 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b10 : ¬ v 10 := u4x0 h.g2.c193 (neg2 b16) (neg2 b21) (neg2 b24)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u3x1 h.g34.c3034 (neg2 b574) b4
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d13687 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : ¬ v 3 := u8x0 (d13657 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b62 : v 62 := u8x0 (d13671 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b21 : v 21 := u8x0 (d13680 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b80 : v 80 := u8x0 (d13686 v h) b508 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b19 : v 19 := u6x5 (d10508 v h) b20 (neg2 b62) (neg2 b80) (neg2 b93) b443
  have b283 : ¬ v 283 := u3x0 h.g15.c1354 (neg2 b80) b26
  have b331 : ¬ v 331 := u3x0 h.g19.c1726 (neg2 b80) b26
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d13688 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : ¬ v 3 := u11x5 (d13636 v h) b7 b80 (neg2 b62) (neg2 b69) (neg2 b2) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d13689 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 7 ∨ v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : v 138 := u8x0 (d13688 v h) b7 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b3 : ¬ v 3 := u11x5 (d13636 v h) b7 b80 (neg2 b62) (neg2 b69) (neg2 b2) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b222 : v 222 := u10x7 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) (neg2 b2) b212
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b78 : v 78 := u10x6 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) (neg2 b33) b159 b154
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u13x13 (d13672 v h) b7 b331 b283 b80 (neg2 b2) (neg2 b62) b333 (neg2 b138) b411 (neg2 b18) b20 (neg2 b17) (neg2 b69)

theorem d13690 (v : Nat → Prop) (h : Inputs v) : v 217 ∨ v 8 ∨ ¬ v 138 ∨ v 7 ∨ v 80 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 81 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : ¬ v 217 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b94 : v 94 := u10x0 (d13592 v h) b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b95 : ¬ v 95 := u4x0 (d10461 v h) (neg2 b26) (neg2 b27) (neg2 b138)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d13691 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 3 ∨ ¬ v 138 ∨ v 7 ∨ v 80 ∨ v 366 ∨ v 318 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 612 ∨ v 81 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b85 : ¬ v 85 := u2x1 h.g12.c1076 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b94 : ¬ v 94 := u4x3 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b25)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b321 : ¬ v 321 := u7x0 (d11579 v h) (neg2 b84) (neg2 b18) (neg2 b93) (neg2 b15) b16 b136
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b78 : v 78 := u10x6 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) (neg2 b33) b159 b154
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d13692 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 59 ∨ v 1 ∨ v 2 ∨ v 540 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  exact u2x2 h.g23.c2076 (neg2 b385) b275

theorem d13693 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 59 ∨ v 1 ∨ v 2 ∨ v 540 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d13694 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 7 ∨ v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : v 138 := u8x0 (d13688 v h) b7 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u9x0 (d13689 v h) b7 b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b217 : ¬ v 217 := u18x0 (d13691 v h) (neg2 b3) (neg2 b138) b7 b80 b366 b318 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b72) (neg2 b57) b612 b81 (neg2 b18) b20 (neg2 b17) (neg2 b69)
  have b8 : v 8 := u12x1 (d13690 v h) b217 (neg2 b138) b7 b80 (neg2 b72) (neg2 b57) b81 (neg2 b29) (neg2 b5) (neg2 b6) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b329 : ¬ v 329 := u6x0 (d13692 v h) b59 b1 b2 b540 (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b281 : ¬ v 281 := u7x0 (d13693 v h) b59 b1 b2 b540 b539 (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b382 : ¬ v 382 := u5x1 (d9924 v h) b60 b442 b16 b441
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38) (neg2 b40)

theorem d13695 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 11 ∨ v 3 ∨ v 2 ∨ v 540 ∨ v 373 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d13696 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 3 ∨ v 2 ∨ v 540 ∨ v 373 ∨ v 539 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b413 : v 413 := u8x0 (d13695 v h) b11 b3 b2 b540 b373 b539 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g23.c2069 (neg2 b375) (neg2 b353) b11

theorem d13697 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 35 ∨ v 331 ∨ v 3 ∨ v 2 ∨ v 333 ∨ ¬ v 138 ∨ v 373 ∨ v 444 ∨ v 330 ∨ v 612 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b334 : v 334 := u7x2 (d10073 v h) (neg2 b84) b2 b331 (neg2 b329) b333 b330
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d13698 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b138 : v 138 := u8x0 (d13688 v h) b7 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b2 : ¬ v 2 := u9x0 (d13689 v h) b7 b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b3 : ¬ v 3 := u9x0 (d13694 v h) b7 b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b58 : v 58 := u6x0 (d9784 v h) (neg2 b72) b109 b108 b3 b107
  have b8 : v 8 := u12x1 (d13690 v h) b217 (neg2 b138) b7 b80 (neg2 b72) (neg2 b57) b81 (neg2 b29) (neg2 b5) (neg2 b6) (neg2 b69)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b413 : v 413 := u15x0 (d13697 v h) b35 b331 b3 b2 b333 (neg2 b138) b373 b444 b330 b612 (neg2 b18) (neg2 b102) (neg2 b17) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b286 : v 286 := u7x3 (d10017 v h) (neg2 b84) b2 (neg2 b281) b283 b282 b285
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b34 : v 34 := u3x2 h.g15.c1376 (neg2 b286) (neg2 b102)
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  have b4 : ¬ v 4 := u4x0 h.g2.c233 (neg2 b8) (neg2 b34) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b44) (neg2 b45)
  have b572 : v 572 := u6x3 (d10197 v h) (neg2 b281) b4 b574 b571 (neg2 b92)
  exact u3x3 h.g34.c3021 (neg2 b572) (neg2 b63) b10

theorem d13699 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b378 : v 378 := u8x2 (d13623 v h) (neg2 b27) b95 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b443 : v 443 := u13x0 (d13637 v h) (neg2 b62) b87 b26 b9 (neg2 b2) (neg2 b3) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  exact u3x3 h.g26.c2294 (neg2 b443) (neg2 b378) b20

theorem d13700 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 443 ∨ ¬ v 138 ∨ v 34 ∨ v 571 ∨ v 4 ∨ ¬ v 3 ∨ v 575 ∨ v 19 ∨ v 572 ∨ v 444 ∨ v 576 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 17 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d13701 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 138 ∨ v 34 ∨ v 571 ∨ v 4 ∨ ¬ v 3 ∨ v 575 ∨ v 19 ∨ v 35 ∨ v 8 ∨ v 444 ∨ v 576 ∨ ¬ v 62 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 17 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d13702 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 411 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 7 ∨ ¬ v 508 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  exact u9x9 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)

theorem d13703 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 443 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b137 : ¬ v 137 := u10x0 (d13699 v h) (neg2 b2) (neg2 b3) (neg2 b7) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b23 : ¬ v 23 := u4x1 h.g3.c314 (neg2 b17) (neg2 b25) (neg2 b31)
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u12x12 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)

theorem d13704 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 19 ∨ ¬ v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b137 : ¬ v 137 := u10x0 (d13699 v h) (neg2 b2) (neg2 b3) (neg2 b7) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b411 : v 411 := u17x0 (d13701 v h) (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b35 b8 b444 b576 (neg2 b62) b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b443 : v 443 := u11x0 (d13702 v h) (neg2 b411) (neg2 b3) b19 (neg2 b7) (neg2 b508) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : v 26 := u12x0 (d13703 v h) (neg2 b443) b78 (neg2 b2) (neg2 b3) (neg2 b7) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b540 : v 540 := u11x3 (d12767 v h) (neg2 b17) (neg2 b26) (neg2 b476) (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d13705 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 218 ∨ ¬ v 3 ∨ v 253 ∨ v 8 ∨ v 21 ∨ v 80 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 81 ∨ ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d13706 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 19 ∨ v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b7 : v 7 := u8x0 (d13698 v h) b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b2 : ¬ v 2 := u10x0 (d13704 v h) (neg2 b3) b19 (neg2 b7) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b88 : v 88 := u13x0 (d13705 v h) b218 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b411 : v 411 := u17x0 (d13701 v h) (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b35 b8 b444 b576 (neg2 b62) b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d13707 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 34 ∨ v 1 ∨ v 4 ∨ v 3 ∨ v 575 ∨ v 19 ∨ v 572 ∨ v 444 ∨ v 576 ∨ v 612 ∨ v 539 ∨ ¬ v 102 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b542 : v 542 := u7x4 (d11549 v h) (neg2 b317) b410 b15 b1 (neg2 b84) b539
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d13708 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 24 ∨ ¬ v 445 ∨ ¬ v 16 ∨ ¬ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d13709 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ v 575 ∨ v 19 ∨ v 572 ∨ ¬ v 7 ∨ v 444 ∨ v 576 ∨ v 612 ∨ ¬ v 18 ∨ v 208 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b413 : v 413 := u16x0 (d13707 v h) b34 b1 b4 b3 b575 b19 b572 b444 b576 b612 b539 (neg2 b102) (neg2 b5) (neg2 b6) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b542 : ¬ v 542 := u5x4 (d9192 v h) (neg2 b359) (neg2 b614) (neg2 b36) (neg2 b7)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b305 : ¬ v 305 := u5x0 (d13708 v h) (neg2 b24) (neg2 b445) (neg2 b16) (neg2 b413)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b59 : ¬ v 59 := u5x4 (d11868 v h) b1 b542 b305 (neg2 b84)
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  have b381 : ¬ v 381 := u5x1 (d9724 v h) b59 b406 b405 b13
  exact u2x2 h.g33.c2950 b381 b65

theorem d13710 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 2 ∨ v 3 ∨ v 575 ∨ v 19 ∨ v 35 ∨ ¬ v 7 ∨ v 444 ∨ v 576 ∨ v 612 ∨ ¬ v 476 ∨ v 539 ∨ v 208 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b374 : ¬ v 374 := u3x0 h.g23.c2062 (neg2 b311) b13
  have b540 : v 540 := u6x3 (d10131 v h) b13 (neg2 b311) b542 b539 (neg2 b84)
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25) (neg2 b30)

theorem d13711 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 540 ∨ ¬ v 281 ∨ v 2 ∨ v 3 ∨ v 35 ∨ v 444 ∨ v 612 ∨ ¬ v 508 ∨ v 539 ∨ ¬ v 102 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b1 : v 1 := u7x2 (d13693 v h) (neg2 b281) b59 b2 b540 b539 (neg2 b69)
  have b11 : v 11 := u7x0 (d13696 v h) b3 b2 b540 b373 b539 (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d13712 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ ¬ v 281 ∨ v 2 ∨ v 3 ∨ v 35 ∨ v 8 ∨ ¬ v 7 ∨ v 444 ∨ ¬ v 508 ∨ v 539 ∨ v 208 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  have b329 : ¬ v 329 := u3x1 h.g31.c2696 (neg2 b542) b2
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b33 : v 33 := u13x0 (d13711 v h) b540 (neg2 b281) b2 b3 b35 b444 b612 (neg2 b508) b539 (neg2 b102) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b59 : v 59 := u7x1 (d13693 v h) (neg2 b281) b1 b2 b540 b539 (neg2 b69)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b78 : v 78 := u8x6 (d11902 v h) b3 (neg2 b33) b169 b164 b159 (neg2 b17) (neg2 b59)
  have b378 : ¬ v 378 := u5x1 (d9908 v h) b60 b8 b426 b425
  exact u2x2 h.g27.c2403 b378 (neg2 b78)

theorem d13713 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b7 : v 7 := u8x0 (d13698 v h) b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b3 : ¬ v 3 := u9x0 (d13706 v h) b19 b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b2 : ¬ v 2 := u15x0 (d13709 v h) b3 b575 b19 b572 (neg2 b7) b444 b576 b612 (neg2 b18) b208 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b413 : v 413 := u14x0 (d13710 v h) b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b540 : v 540 := u13x0 (d13712 v h) (neg2 b281) b2 b3 b35 b8 (neg2 b7) b444 (neg2 b508) b539 b208 (neg2 b17) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b4 : v 4 := u6x1 (d10197 v h) (neg2 b281) b574 b572 b571 (neg2 b92)
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b23 : ¬ v 23 := u4x3 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b78 : v 78 := u6x0 (d9808 v h) (neg2 b57) b144 b143 b2 b142
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b26 : v 26 := u6x1 (d4425 v h) (neg2 b78) b608 b414 b610 (neg2 b101)
  exact u9x9 (d12817 v h) (neg2 b34) (neg2 b30) b58 (neg2 b17) (neg2 b26) b123 (neg2 b18) b124 (neg2 b75)

theorem d13714 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 1 ∨ v 4 ∨ v 3 ∨ v 2 ∨ v 572 ∨ v 35 ∨ v 444 ∨ v 612 ∨ v 539 ∨ ¬ v 102 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b15 : v 15 := u7x2 (d11549 v h) (neg2 b317) b410 b1 b542 (neg2 b84) b539
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d13715 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : v 7 := u8x0 (d13698 v h) b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b19 : v 19 := u8x0 (d13713 v h) b21 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b413 : v 413 := u14x0 (d13714 v h) b1 b4 b3 b2 b572 b35 b444 b612 b539 (neg2 b102) (neg2 b5) (neg2 b6) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b540 : v 540 := u13x0 (d13712 v h) (neg2 b281) b2 b3 b35 b8 (neg2 b7) b444 (neg2 b508) b539 b208 (neg2 b17) (neg2 b69)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d13716 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b21 : v 21 := u7x0 (d13715 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b138 : v 138 := u8x0 (d13688 v h) b7 (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b2 : ¬ v 2 := u10x8 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 b212
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b281 : ¬ v 281 := u7x0 (d13693 v h) b59 b1 b2 b540 b539 (neg2 b69)
  have b329 : ¬ v 329 := u6x0 (d13692 v h) b59 b1 b2 b540 (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d13717 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b7 : v 7 := u7x0 (d13716 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b3 : ¬ v 3 := u10x1 (d13704 v h) (neg2 b2) b19 (neg2 b7) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  exact u15x15 (d13709 v h) (neg2 b2) b3 b575 b19 b572 (neg2 b7) b444 b576 b612 (neg2 b18) b208 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)

theorem d13718 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b508 : v 508 := u7x0 (d13687 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b476 : v 476 := u6x2 (d13048 v h) b208 (neg2 b508) b207 (neg2 b173) b206
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b21 : v 21 := u7x0 (d13715 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b7 : v 7 := u7x0 (d13716 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b2 : ¬ v 2 := u7x0 (d13717 v h) (neg2 b18) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b3 : ¬ v 3 := u9x6 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) b20 (neg2 b17)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b413 : v 413 := u14x0 (d13710 v h) b2 b3 b575 b19 b35 (neg2 b7) b444 b576 b612 (neg2 b476) b539 b208 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u3x1 h.g34.c3033 (neg2 b574) b3
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d13719 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 576 ∨ v 8 ∨ v 476 ∨ v 575 ∨ v 18 ∨ v 475 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u6x0 (d10201 v h) b20 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13720 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 411 ∨ v 8 ∨ v 476 ∨ v 18 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b414 : ¬ v 414 := u9x0 (d13719 v h) b576 b8 b476 b575 b18 b475 b20 (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u3x1 h.g35.c3077 (neg2 b578) b20
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13721 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 62 ∨ v 7 ∨ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b576 : v 576 := u7x0 (d13720 v h) b411 b8 b476 b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d13722 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 39 ∨ v 576 ∨ ¬ v 74 ∨ v 79 ∨ v 21 ∨ v 508 ∨ v 476 ∨ v 187 ∨ ¬ v 2 ∨ v 575 ∨ v 18 ∨ v 475 ∨ v 507 ∨ v 189 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b293 : ¬ v 293 := u6x0 (d10201 v h) b20 b576 b578 b575 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d13723 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 414 ∨ ¬ v 378 ∨ v 7 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b373 : v 373 := u7x4 (d12913 v h) b414 b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  exact u4x4 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373) (neg2 b411)

theorem d13724 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 21 ∨ v 33 ∨ v 35 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ v 1 ∨ v 19 ∨ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b329 : ¬ v 329 := u18x0 (d13722 v h) (neg2 b39) b576 (neg2 b74) b79 b21 b508 b476 b187 (neg2 b2) b575 b18 b475 b507 b189 b20 (neg2 b5) (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b341 : ¬ v 341 := u3x1 h.g35.c3077 (neg2 b578) b20
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b373 : v 373 := u8x3 (d12839 v h) b7 b375 (neg2 b293) b298 b297 b294 (neg2 b84)
  have b59 : ¬ v 59 := u15x0 (d12775 v h) b33 (neg2 b34) (neg2 b359) b576 b1 (neg2 b477) b539 b575 b7 (neg2 b509) (neg2 b2) (neg2 b93) (neg2 b102) (neg2 b84)
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d13725 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 33 ∨ v 35 ∨ v 62 ∨ v 7 ∨ v 1 ∨ v 19 ∨ v 18 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u13x0 (d13724 v h) b21 b33 b35 b476 (neg2 b378) b7 b1 b19 b18 b20 (neg2 b5) (neg2 b69)
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b61 : ¬ v 61 := u9x1 (d6513 v h) b19 b444 b443 b575 b20 b475 (neg2 b93) b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  exact u14x14 (d13625 v h) b35 b192 (neg2 b13) (neg2 b75) b63 b79 (neg2 b377) b444 b443 b21 (neg2 b2) b194 (neg2 b5) (neg2 b376)

theorem d13726 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 576 ∨ v 26 ∨ v 476 ∨ v 575 ∨ v 18 ∨ v 475 ∨ v 20 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b477 : v 477 := u5x2 (d10361 v h) b26 (neg2 b329) b476 b475
  have b293 : ¬ v 293 := u6x0 (d10201 v h) b20 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13727 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 26 ∨ v 476 ∨ ¬ v 378 ∨ v 7 ∨ v 18 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b329 : ¬ v 329 := u9x0 (d13726 v h) b576 b26 b476 b575 b18 b475 b20 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b341 : ¬ v 341 := u3x1 h.g35.c3077 (neg2 b578) b20
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d13728 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 7 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u6x0 (d13718 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b8 : v 8 := u8x0 (d13721 v h) b62 b7 b18 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b21 : v 21 := u11x0 (d13725 v h) b33 b35 b62 b7 b1 b19 b18 b20 (neg2 b5) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b576 : v 576 := u8x0 (d13727 v h) b26 b476 (neg2 b378) b7 b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d13729 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 378 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 252 ∨ ¬ v 2 ∨ v 159 ∨ ¬ v 29 ∨ v 154 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b95 : v 95 := u8x1 (d13623 v h) (neg2 b27) b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u5x2 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b95) (neg2 b94)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d13730 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u6x0 (d13718 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b62 : v 62 := u7x0 (d13728 v h) b7 b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b476 : v 476 := u8x3 (d9531 v h) b20 (neg2 b93) b575 b475 b19 (neg2 b62) b443
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b378 : ¬ v 378 := u11x2 (d13098 v h) b19 b20 b373 b7 (neg2 b93) b576 b444 (neg2 b137) b18 (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b379 : ¬ v 379 := u8x2 (d11781 v h) (neg2 b411) b374 b375 (neg2 b5) (neg2 b6) (neg2 b137) (neg2 b69)
  have b94 : ¬ v 94 := u12x0 (d13729 v h) b378 (neg2 b75) (neg2 b74) b252 (neg2 b2) b159 (neg2 b29) b154 (neg2 b5) (neg2 b6) (neg2 b69)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b8 : v 8 := u10x1 (d13592 v h) b94 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b10 : v 10 := u8x1 (d13532 v h) b95 b9 b378 b252 (neg2 b6) (neg2 b5) b247
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b347 : ¬ v 347 := u12x1 (d13116 v h) (neg2 b10) b9 (neg2 b8) b349 (neg2 b36) (neg2 b17) (neg2 b93) (neg2 b3) (neg2 b102) b348 (neg2 b84)
  have b382 : ¬ v 382 := u3x1 h.g24.c2172 (neg2 b411) b16
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b40 : ¬ v 40 := u4x3 h.g5.c448 (neg2 b31) (neg2 b32) (neg2 b39)
  exact u5x5 (d9999 v h) (neg2 b66) b379 b40 b538 b537

theorem d13731 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 33 ∨ v 373 ∨ v 540 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 576 ∨ v 62 ∨ ¬ v 3 ∨ v 443 ∨ ¬ v 29 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b27 : v 27 := u11x0 (d13480 v h) b33 (neg2 b377) b63 b444 b62 b443 b21 b20 (neg2 b3) (neg2 b6)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d13732 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b7 : v 7 := u6x0 (d13730 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b18 : ¬ v 18 := u6x0 (d13718 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b576 : v 576 := u7x0 (d13720 v h) b411 b8 b476 b18 b20 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b21 : v 21 := u15x0 (d13731 v h) b33 b373 b540 b444 (neg2 b377) (neg2 b576) b62 (neg2 b3) b443 (neg2 b29) b20 (neg2 b5) (neg2 b6) (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b92 : ¬ v 92 := u8x4 (d13685 v h) (neg2 b347) b10 b4 b572 b571 b411 b60
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d13733 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b18 : ¬ v 18 := u6x0 (d13718 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b7 : v 7 := u6x0 (d13730 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b62 : v 62 := u6x0 (d13732 v h) b20 (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b80 : ¬ v 80 := u6x2 (d10508 v h) b20 (neg2 b62) (neg2 b93) b443 b19
  have b411 : v 411 := u10x3 (d13085 v h) b19 b443 b575 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b94 : ¬ v 94 := u12x0 (d13729 v h) b378 (neg2 b75) (neg2 b74) b252 (neg2 b2) b159 (neg2 b29) b154 (neg2 b5) (neg2 b6) (neg2 b69)
  have b27 : ¬ v 27 := u8x0 (d13623 v h) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d13734 (v : Nat → Prop) (h : Inputs v) : v 299 ∨ v 33 ∨ v 34 ∨ v 63 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : ¬ v 299 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d13735 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b63 : ¬ v 63 := u5x0 (d13514 v h) (neg2 b544) (neg2 b540) (neg2 b6) (neg2 b5)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u11x0 (d13515 v h) b508 (neg2 b378) b7 (neg2 b20) b476 b475 b507 (neg2 b17) (neg2 b18) b59
  have b36 : v 36 := u9x0 (d13517 v h) b34 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d13736 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 2 ∨ v 8 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d13737 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 575 ∨ v 21 ∨ v 576 ∨ ¬ v 102 ∨ v 33 ∨ v 34 ∨ v 508 ∨ v 7 ∨ v 8 ∨ v 62 ∨ v 475 ∨ v 507 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : ¬ v 375 := u5x2 (d7728 v h) (neg2 b359) (neg2 b414) (neg2 b6) (neg2 b5)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d13739 (v : Nat → Prop) (h : Inputs v) : v 575 ∨ v 21 ∨ v 576 ∨ v 33 ∨ v 34 ∨ v 208 ∨ v 7 ∨ v 8 ∨ v 62 ∨ v 475 ∨ v 507 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : ¬ v 575 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b414 : ¬ v 414 := u16x0 (d13737 v h) b575 b21 b576 (neg2 b102) b33 b34 b508 b7 b8 b62 b475 b507 (neg2 b5) (neg2 b6) (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  exact u3x3 h.g23.c2062 (neg2 b374) (neg2 b311) b13

theorem d13740 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 101 ∨ v 94 ∨ v 27 ∨ v 444 ∨ v 7 ∨ v 339 ∨ v 291 ∨ v 8 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  have b217 : v 217 := u10x6 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 (neg2 b6) (neg2 b5) b212
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d13741 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b63 : v 63 := u7x2 (d13506 v h) b347 b33 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d13742 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b444 : ¬ v 444 := u9x0 (d13735 v h) (neg2 b2) (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b27 : ¬ v 27 := u10x0 (d13736 v h) (neg2 b2) b8 (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) b60
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b575 : ¬ v 575 := u13x0 (d13740 v h) (neg2 b101) b94 b27 b444 b7 b339 b291 b8 b19 (neg2 b5) (neg2 b6) b212
  have b21 : ¬ v 21 := u11x0 (d13741 v h) (neg2 b29) (neg2 b102) b508 (neg2 b36) (neg2 b3) b62 (neg2 b18) (neg2 b20) (neg2 b17) b60
  have b576 : v 576 := u14x2 (d13739 v h) b575 b21 b33 b34 b208 b7 b8 b62 b475 b507 (neg2 b5) (neg2 b6) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b443 : ¬ v 443 := u3x2 (d11635 v h) b21 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b445 : ¬ v 445 := u9x0 (d13479 v h) b27 b33 (neg2 b377) b63 b62 b21 (neg2 b3) (neg2 b6)
  exact u5x5 (d10345 v h) b21 (neg2 b347) b445 b443 b444

theorem d13743 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 88 ∨ v 21 ∨ ¬ v 29 ∨ v 253 ∨ v 218 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b73 : v 73 := u2x0 h.g10.c865 b79
  exact u13x13 (d13705 v h) b88 b218 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)

theorem d13744 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 21 ∨ v 33 ∨ v 34 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d13745 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b2 : ¬ v 2 := u8x0 (d13742 v h) (neg2 b3) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b21 : ¬ v 21 := u11x0 (d13741 v h) (neg2 b29) (neg2 b102) b508 (neg2 b36) (neg2 b3) b62 (neg2 b18) (neg2 b20) (neg2 b17) b60
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b575 : ¬ v 575 := u10x0 (d13743 v h) b88 b21 (neg2 b29) b253 b218 b8 (neg2 b3) (neg2 b17) (neg2 b69)
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b347 : ¬ v 347 := u8x0 (d13649 v h) b443 b444 b576 b21 b2 b19 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d13746 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 7 ∨ v 576 ∨ v 8 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b3 : ¬ v 3 := u7x0 (d13745 v h) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b70 : ¬ v 70 := u2x0 (d9089 v h) b3
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b575 : v 575 := u14x0 (d13739 v h) b21 b576 b33 b34 b208 b7 b8 b62 b475 b507 (neg2 b5) (neg2 b6) (neg2 b69)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b341 : ¬ v 341 := u7x2 (d10537 v h) b7 b379 b58 b70 b346 b345
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d13747 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 576 ∨ v 8 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b3 : ¬ v 3 := u7x0 (d13745 v h) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b21 : v 21 := u10x0 (d13746 v h) b7 b576 b8 b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b509 : v 509 := u9x0 (d12243 v h) b393 b413 b3 (neg2 b378) b7 b33 b508 b34
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  exact u2x2 h.g25.c2207 (neg2 b418) b49

theorem d13748 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 19 ∨ v 35 ∨ v 2 ∨ ¬ v 7 ∨ v 576 ∨ v 33 ∨ v 34 ∨ v 208 ∨ ¬ v 102 ∨ v 443 ∨ v 444 ∨ v 476 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b347 : ¬ v 347 := u8x0 (d13649 v h) b443 b444 b576 b21 b2 b19 (neg2 b69)
  have b300 : ¬ v 300 := u2x0 h.g17.c1474 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  exact u5x5 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509) (neg2 b102)

theorem d13749 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ v 8 ∨ v 3 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b475 : ¬ v 475 := u4x0 (d13466 v h) (neg2 b17) (neg2 b18) (neg2 b376)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b49 : ¬ v 49 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b52)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  exact u2x2 h.g25.c2202 (neg2 b417) b281

theorem d13750 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 62 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b3 : ¬ v 3 := u7x0 (d13745 v h) b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u4x0 (d13658 v h) (neg2 b138) b411 b60
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b20 : v 20 := u5x0 (d13733 v h) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b21 : ¬ v 21 := u9x0 (d13749 v h) (neg2 b29) b8 b3 b62 (neg2 b18) (neg2 b20) (neg2 b17) b60
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b7 : v 7 := u9x0 (d13747 v h) b576 b8 b62 (neg2 b18) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u16x16 (d13748 v h) b21 b19 b35 b2 (neg2 b7) b576 b33 b34 b208 (neg2 b102) b443 b444 b476 (neg2 b18) (neg2 b17) (neg2 b69)

theorem d13751 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 2 ∨ ¬ v 138 ∨ ¬ v 5 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

end Cached8101.AsymSevenEight
