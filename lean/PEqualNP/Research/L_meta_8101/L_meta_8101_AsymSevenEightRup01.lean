import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup00

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d4564 (v : Nat → Prop) (h : Inputs v) : v 299 ∨ v 613 ∨ ¬ v 23 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : ¬ v 299 := fun z => rejected (Or.inl z)
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b88 : ¬ v 88 := u2x1 h.g8.c690 (neg2 b122)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b508 : ¬ v 508 := u4x0 (d4560 v h) b443 (neg2 b66) (neg2 b174)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b77 : v 77 := u2x0 h.g18.c1659 (neg2 b66)
  have b270 : ¬ v 270 := u2x0 h.g14.c1266 (neg2 b77)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b359 : ¬ v 359 := u3x1 h.g29.c2574 (neg2 b510) b39
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b271 : ¬ v 271 := u2x0 h.g14.c1267 b81
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b568 : ¬ v 568 := u2x0 h.g34.c2974 b65
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b514 : v 514 := u5x4 h.g29.c2586 b33 b511 b512 b513
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b534 : v 534 := u5x4 h.g30.c2641 b39 b531 b532 b533
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b55 : v 55 := u2x1 h.g30.c2640 (neg2 b534)
  have b275 : v 275 := u7x0 (d4562 v h) b403 b395 b406 b398 (neg2 b23) (neg2 b174)
  have b585 : ¬ v 585 := u3x0 h.g36.c3148 (neg2 b275) b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b274 : v 274 := u6x5 h.g14.c1278 b53 b270 b271 b272 b273
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  have b24 : ¬ v 24 := u4x1 h.g5.c420 (neg2 b23) (neg2 b55) (neg2 b56)
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  have b61 : ¬ v 61 := u3x1 h.g38.c3357 (neg2 b604) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b9 : ¬ v 9 := u7x0 (d4563 v h) (neg2 b377) (neg2 b275) b568 b570 (neg2 b25) (neg2 b174)
  have b567 : ¬ v 567 := u3x0 h.g34.c2971 (neg2 b379) b9
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  exact u3x3 h.g34.c2984 (neg2 b569) (neg2 b275) b1

theorem d4565 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 397 ∨ v 613 ∨ v 39 ∨ v 508 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inl z))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b359 : ¬ v 359 := u3x1 h.g29.c2574 (neg2 b510) b39
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b568 : ¬ v 568 := u2x0 h.g34.c2974 b65
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b9 : v 9 := u5x0 h.g24.c2115 b395 b396 b397 b398
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b569 : ¬ v 569 := u3x0 h.g34.c2984 (neg2 b275) b1
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4566 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ ¬ v 9 ∨ v 393 ∨ v 389 ∨ v 613 ∨ v 39 ∨ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b568 : v 568 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b65 : v 65 := u2x1 h.g34.c2974 (neg2 b568)
  have b61 : ¬ v 61 := u3x1 h.g34.c2978 (neg2 b568) b5
  have b62 : ¬ v 62 := u3x1 h.g34.c2979 (neg2 b568) b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u8x8 (d4452 v h) b323 b388 b391 b387 b392 b389 b393 (neg2 b174)

theorem d4567 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 314 ∨ v 374 ∨ v 316 ∨ v 39 ∨ v 508 ∨ v 507 ∨ v 33 ∨ v 312 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2566 (neg2 b311) b39
  have b313 : v 313 := u5x4 (d4237 v h) b314 (neg2 b311) b312 b316
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b82 : v 82 := u2x1 h.g18.c1575 (neg2 b313)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b372 : ¬ v 372 := u2x0 h.g23.c2038 (neg2 b82)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4568 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 613 ∨ ¬ v 23 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b508 : ¬ v 508 := u4x0 (d4560 v h) b443 (neg2 b66) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b299 : v 299 := u7x0 (d4564 v h) b613 (neg2 b23) (neg2 b25) b33 (neg2 b66) (neg2 b174)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b275 : ¬ v 275 := u8x0 (d4565 v h) b397 b613 b39 b508 (neg2 b25) b33 (neg2 b174)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b360 : ¬ v 360 := u2x0 h.g22.c1940 (neg2 b66)
  have b312 : ¬ v 312 := u2x0 h.g18.c1568 (neg2 b66)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b362 : ¬ v 362 := u3x0 h.g22.c1956 (neg2 b84) b13
  have b314 : ¬ v 314 := u3x0 h.g18.c1584 (neg2 b84) b13
  have b568 : ¬ v 568 := u8x0 (d4566 v h) (neg2 b9) b393 b389 b613 b39 b33 (neg2 b174)
  have b311 : ¬ v 311 := u10x0 (d4567 v h) b314 b374 b316 b39 b508 b507 b33 b312 b373
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b361 : v 361 := u5x3 (d4240 v h) b362 (neg2 b359) b364 b360
  have b403 : v 403 := u5x1 h.g24.c2137 b13 b404 b405 b406
  have b83 : v 83 := u2x1 h.g22.c1947 (neg2 b361)
  have b381 : ¬ v 381 := u2x1 h.g24.c2128 (neg2 b403)
  exact u2x2 h.g33.c2957 b381 (neg2 b83)

theorem d4569 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 152 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b508 : ¬ v 508 := u4x0 (d4560 v h) b443 (neg2 b66) (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b300 : ¬ v 300 := u2x0 h.g17.c1477 (neg2 b66)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b613 : ¬ v 613 := u7x0 (d4561 v h) (neg2 b23) b152 b508 b33 (neg2 b66) (neg2 b174)
  have b299 : v 299 := u7x0 (d4564 v h) b613 (neg2 b23) (neg2 b25) b33 (neg2 b66) (neg2 b174)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b275 : ¬ v 275 := u8x0 (d4565 v h) b397 b613 b39 b508 (neg2 b25) b33 (neg2 b174)
  have b9 : ¬ v 9 := u7x0 (d4568 v h) b613 (neg2 b23) (neg2 b25) b33 (neg2 b66) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b7 : v 7 := u9x1 (d4096 v h) b275 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b5 : v 5 := u9x5 (d4124 v h) b275 b395 b396 b388 b387 b9 (neg2 b27) (neg2 b29)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4570 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 275 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b7 : v 7 := u9x1 (d4096 v h) b275 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b5 : v 5 := u9x5 (d4124 v h) b275 b395 b396 b388 b387 b9 (neg2 b27) (neg2 b29)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4571 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 350 ∨ v 302 ∨ v 9 ∨ v 508 ∨ v 507 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b300 : ¬ v 300 := u2x0 h.g17.c1477 (neg2 b66)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b82 : ¬ v 82 := u4x0 (d4570 v h) b275 b9 (neg2 b174)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  exact u2x2 h.g23.c2039 (neg2 b372) (neg2 b83)

theorem d4572 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 84 ∨ v 508 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b275 : v 275 := u8x0 (d4571 v h) b350 b302 b9 b508 b507 (neg2 b66) (neg2 b174)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d4573 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ v 38 ∨ ¬ v 84 ∨ v 508 ∨ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b541 : ¬ v 541 := u3x0 h.g31.c2687 (neg2 b275) b1
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b353 : ¬ v 353 := u3x1 h.g29.c2573 (neg2 b510) b38
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b64 : ¬ v 64 := u3x1 h.g39.c3442 (neg2 b612) b38
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d4574 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 9 ∨ v 153 ∨ v 142 ∨ v 152 ∨ v 150 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d4575 (v : Nat → Prop) (h : Inputs v) : v 152 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b152 : ¬ v 152 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b508 : ¬ v 508 := u4x0 (d4560 v h) b443 (neg2 b66) (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b23 : ¬ v 23 := u6x0 (d4569 v h) b152 (neg2 b25) b33 (neg2 b66) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b9 : v 9 := u6x0 (d4572 v h) (neg2 b84) b508 b33 (neg2 b66) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b275 : ¬ v 275 := u7x0 (d4573 v h) b1 b38 (neg2 b84) b508 b33 (neg2 b174)
  have b78 : v 78 := u7x0 (d4574 v h) (neg2 b9) b153 b142 b152 b150 (neg2 b174)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  exact u8x8 (d4090 v h) b275 b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)

theorem d4576 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b152 : v 152 := u5x0 (d4575 v h) (neg2 b25) b33 (neg2 b66) (neg2 b174)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4577 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 275 ∨ ¬ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  exact u8x8 (d4090 v h) b275 b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)

theorem d4578 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 9 ∨ v 142 ∨ v 148 ∨ v 147 ∨ v 145 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d4579 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 30 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b25 : ¬ v 25 := u4x0 (d4576 v h) b33 (neg2 b66) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b84 : v 84 := u2x1 h.g7.c675 (neg2 b117)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b78 : v 78 := u7x0 (d4578 v h) (neg2 b9) b142 b148 b147 b145 (neg2 b174)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b508 : ¬ v 508 := u4x0 (d4560 v h) b443 (neg2 b66) (neg2 b174)
  exact u7x7 (d4573 v h) (neg2 b275) b1 b38 (neg2 b84) b508 b33 (neg2 b174)

theorem d4580 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 475 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b443 : v 443 := u4x1 (d4560 v h) (neg2 b508) (neg2 b66) (neg2 b174)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  exact u4x4 (d4385 v h) (neg2 b40) (neg2 b443) (neg2 b476) (neg2 b174)

theorem d4581 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u4x0 (d4576 v h) b33 (neg2 b66) (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4582 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b25 : ¬ v 25 := u4x0 (d4576 v h) b33 (neg2 b66) (neg2 b174)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b508 : ¬ v 508 := u4x0 (d4580 v h) b475 (neg2 b66) (neg2 b174)
  have b84 : v 84 := u4x0 (d4581 v h) b33 (neg2 b66) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b9 : v 9 := u6x0 (d4572 v h) (neg2 b84) b508 b33 (neg2 b66) (neg2 b174)
  have b30 : ¬ v 30 := u5x1 (d4579 v h) (neg2 b9) b33 (neg2 b66) (neg2 b174)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b78 : v 78 := u7x0 (d4578 v h) (neg2 b9) b142 b148 b147 b145 (neg2 b174)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b567 : ¬ v 567 := u2x0 h.g33.c2961 (neg2 b78)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b569 : ¬ v 569 := u3x0 h.g34.c2984 (neg2 b275) b1
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b359 : ¬ v 359 := u3x1 h.g29.c2574 (neg2 b510) b39
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b568 : v 568 := u5x2 h.g33.c2958 (neg2 b91) b567 b569 b570
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  exact u2x2 h.g34.c2974 (neg2 b568) b65

theorem d4587 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 177 ∨ ¬ v 9 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d4588 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 338 ∨ ¬ v 9 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g20.c1782 (neg2 b91) b5
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b323 : ¬ v 323 := u3x1 h.g26.c2317 (neg2 b446) b17
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b337 : v 337 := u6x2 h.g19.c1750 (neg2 b335) b336 b338 b339 b340
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4589 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 9 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b291 : ¬ v 291 := u3x0 h.g16.c1410 (neg2 b91) b5
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b444 : ¬ v 444 := u5x0 (d4587 v h) b177 (neg2 b9) (neg2 b66) (neg2 b174)
  have b446 : ¬ v 446 := u5x0 (d4588 v h) b338 (neg2 b9) (neg2 b66) (neg2 b174)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b289 : v 289 := u6x2 h.g15.c1378 (neg2 b287) b288 b290 b291 b292
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  exact u8x8 (d4090 v h) b275 b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)

theorem d4590 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4591 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u3x0 (d4590 v h) (neg2 b66) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 (d4589 v h) (neg2 b84) (neg2 b66) (neg2 b174)
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b508 : ¬ v 508 := u4x0 (d4580 v h) b475 (neg2 b66) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b507 : ¬ v 507 := u4x3 h.g42.c3899 (neg2 b174) (neg2 b244) (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  exact u8x8 (d4571 v h) b275 b350 b302 b9 b508 b507 (neg2 b66) (neg2 b174)

theorem d4592 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 446 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b323 : ¬ v 323 := u3x1 h.g26.c2317 (neg2 b446) b17
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b84 : v 84 := u3x0 (d4590 v h) (neg2 b66) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 (d4589 v h) (neg2 b84) (neg2 b66) (neg2 b174)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1782 (neg2 b91) b5
  have b338 : ¬ v 338 := u3x0 h.g20.c1775 (neg2 b84) b5
  have b337 : v 337 := u6x2 h.g19.c1750 (neg2 b335) b336 b338 b339 b340
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  exact u9x9 (d4099 v h) b323 b5 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)

theorem d4593 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 30 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u3x0 (d4590 v h) (neg2 b66) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 (d4589 v h) (neg2 b84) (neg2 b66) (neg2 b174)
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b508 : ¬ v 508 := u4x0 (d4580 v h) b475 (neg2 b66) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b507 : ¬ v 507 := u4x3 h.g42.c3900 (neg2 b174) (neg2 b244) (neg2 b446)
  have b478 : v 478 := u5x1 (d4049 v h) (neg2 b174) (neg2 b446) b475 b205
  have b509 : ¬ v 509 := u4x3 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b446)
  have b275 : v 275 := u8x0 (d4571 v h) b350 b302 b9 b508 b507 (neg2 b66) (neg2 b174)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b353 : ¬ v 353 := u3x1 h.g28.c2447 (neg2 b478) b30
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b64 : ¬ v 64 := u3x1 h.g38.c3401 (neg2 b608) b30
  have b5 : v 5 := u4x0 (d4592 v h) (neg2 b446) (neg2 b66) (neg2 b174)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2687 (neg2 b541) (neg2 b275) b1

theorem d4594 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u3x0 (d4590 v h) (neg2 b66) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 (d4589 v h) (neg2 b84) (neg2 b66) (neg2 b174)
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b508 : ¬ v 508 := u4x0 (d4580 v h) b475 (neg2 b66) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b275 : v 275 := u8x0 (d4571 v h) b350 b302 b9 b508 b507 (neg2 b66) (neg2 b174)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b476 : ¬ v 476 := u3x0 h.g28.c2433 (neg2 b66) b32
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b365 : ¬ v 365 := u3x1 h.g28.c2449 (neg2 b478) b32
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d4595 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b33 : v 33 := u3x0 (d4582 v h) (neg2 b66) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b475 : ¬ v 475 := u3x0 h.g27.c2418 (neg2 b371) b25
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b508 : ¬ v 508 := u4x0 (d4580 v h) b475 (neg2 b66) (neg2 b174)
  have b84 : v 84 := u3x0 (d4590 v h) (neg2 b66) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 (d4589 v h) (neg2 b84) (neg2 b66) (neg2 b174)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b445 : ¬ v 445 := u3x0 (d4591 v h) (neg2 b66) (neg2 b174)
  have b444 : ¬ v 444 := u3x0 (d4594 v h) (neg2 b66) (neg2 b174)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b507 : ¬ v 507 := u4x3 h.g42.c3900 (neg2 b174) (neg2 b244) (neg2 b446)
  have b478 : v 478 := u5x1 (d4049 v h) (neg2 b174) (neg2 b446) b475 b205
  have b5 : v 5 := u4x0 (d4592 v h) (neg2 b446) (neg2 b66) (neg2 b174)
  have b30 : v 30 := u4x1 (d4593 v h) (neg2 b446) (neg2 b66) (neg2 b174)
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b275 : v 275 := u8x0 (d4571 v h) b350 b302 b9 b508 b507 (neg2 b66) (neg2 b174)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b541 : ¬ v 541 := u3x0 h.g31.c2687 (neg2 b275) b1
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b64 : ¬ v 64 := u3x1 h.g38.c3360 (neg2 b604) b22
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d4597 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 275 ∨ v 614 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4598 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 446 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b507 : ¬ v 507 := u4x3 h.g42.c3900 (neg2 b174) (neg2 b244) (neg2 b446)
  have b508 : ¬ v 508 := u4x3 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b446)
  have b509 : ¬ v 509 := u4x3 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b446)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : v 478 := u5x1 (d4049 v h) (neg2 b174) (neg2 b446) b475 b205
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b33 : v 33 := u4x0 (d4597 v h) (neg2 b275) b614 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d4599 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 117 ∨ v 112 ∨ v 115 ∨ v 110 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4600 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b507 : ¬ v 507 := u4x3 h.g42.c3900 (neg2 b174) (neg2 b244) (neg2 b446)
  have b508 : ¬ v 508 := u4x3 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b446)
  have b509 : ¬ v 509 := u4x3 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b446)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b275 : ¬ v 275 := u3x0 (d4598 v h) (neg2 b446) (neg2 b174)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b80 : ¬ v 80 := u2x1 h.g23.c2036 (neg2 b372)
  have b81 : ¬ v 81 := u2x1 h.g23.c2037 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  have b84 : ¬ v 84 := u3x1 h.g21.c1865 (neg2 b350) b9
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b33 : ¬ v 33 := u6x0 (d4599 v h) b117 b112 b115 b110 (neg2 b174)
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d4601 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 443 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b17 : v 17 := u3x2 h.g26.c2292 (neg2 b443) (neg2 b371)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4602 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b17 : v 17 := u3x2 h.g26.c2292 (neg2 b443) (neg2 b371)
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b84 : v 84 := u3x0 (d4601 v h) (neg2 b443) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  exact u4x4 (d4377 v h) (neg2 b34) (neg2 b443) (neg2 b476) (neg2 b174)

theorem d4603 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 18 ∨ v 146 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d4604 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 476 ∨ v 25 ∨ v 142 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b13 : v 13 := u3x2 h.g23.c2045 (neg2 b372) (neg2 b381)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  exact u6x6 h.g9.c808 b18 b145 b146 b147 b148 b149

theorem d4606 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 542 ∨ ¬ v 275 ∨ v 540 ∨ ¬ v 84 ∨ ¬ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b541 : ¬ v 541 := u3x0 h.g31.c2687 (neg2 b275) b1
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d4607 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 1 ∨ v 148 ∨ v 147 ∨ ¬ v 17 ∨ v 142 ∨ v 145 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d4608 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 374 ∨ ¬ v 63 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b359 : ¬ v 359 := u3x1 h.g38.c3418 (neg2 b610) b31
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b1 : v 1 := u6x0 (d4606 v h) b542 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b78 : v 78 := u8x0 (d4607 v h) (neg2 b1) b148 b147 (neg2 b17) b142 b145 (neg2 b174)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b567 : ¬ v 567 := u2x0 h.g33.c2961 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b311 : v 311 := u2x1 h.g34.c2983 (neg2 b569)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  exact u3x3 h.g23.c2062 (neg2 b374) (neg2 b311) b13

theorem d4609 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 63 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b30 : ¬ v 30 := u9x0 (d4608 v h) (neg2 b374) (neg2 b63) (neg2 b17) (neg2 b84) b33 (neg2 b61) b9 (neg2 b174)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b1 : v 1 := u6x0 (d4606 v h) b542 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : v 78 := u8x0 (d4607 v h) (neg2 b1) b148 b147 (neg2 b17) b142 b145 (neg2 b174)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b305 : v 305 := u2x1 h.g31.c2686 (neg2 b541)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  exact u3x3 h.g23.c2061 (neg2 b374) (neg2 b305) b11

theorem d4610 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 7 ∨ v 275 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  exact u9x9 (d4096 v h) b275 b7 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)

theorem d4611 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 275 ∨ ¬ v 17 ∨ v 142 ∨ v 33 ∨ ¬ v 61 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u5x0 (d4610 v h) b7 b275 b9 (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b148 : v 148 := u8x2 (d4607 v h) b78 (neg2 b1) b147 (neg2 b17) b142 b145 (neg2 b174)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4612 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 325 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b275 : ¬ v 275 := u4x1 (d4597 v h) b33 b614 (neg2 b174)
  have b1 : ¬ v 1 := u8x0 (d4611 v h) b275 (neg2 b17) b142 b33 (neg2 b61) b9 (neg2 b174)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d4613 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 25 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4614 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 613 ∨ v 539 ∨ ¬ v 13 ∨ ¬ v 372 ∨ ¬ v 15 ∨ v 540 ∨ ¬ v 508 ∨ v 355 ∨ v 148 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b555 : ¬ v 555 := u3x0 h.g32.c2834 (neg2 b371) b33
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b305 : ¬ v 305 := u3x1 h.g39.c3450 (neg2 b613) b38
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b557 : ¬ v 557 := u2x0 h.g33.c2850 b305
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b11 : v 11 := u3x2 h.g23.c2044 (neg2 b372) (neg2 b380)
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b585 : ¬ v 585 := u3x0 h.g36.c3154 (neg2 b317) b40
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b12 : v 12 := u3x2 h.g21.c1919 (neg2 b357) (neg2 b92)
  have b10 : ¬ v 10 := u4x0 h.g2.c219 (neg2 b12) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  exact u14x14 (d4392 v h) b16 b583 b555 b10 b585 b557 b441 b439 b584 b556 b34 b440 b251 b250

theorem d4615 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ v 1 ∨ ¬ v 13 ∨ ¬ v 372 ∨ ¬ v 15 ∨ v 540 ∨ v 568 ∨ ¬ v 508 ∨ v 355 ∨ v 435 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 109 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b23 : ¬ v 23 := u5x0 (d4613 v h) b25 b33 (neg2 b61) (neg2 b174)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b555 : ¬ v 555 := u3x0 h.g32.c2834 (neg2 b371) b33
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b30 : ¬ v 30 := u14x0 (d4614 v h) (neg2 b613) b539 (neg2 b13) (neg2 b372) (neg2 b15) b540 (neg2 b508) b355 b148 (neg2 b84) b33 (neg2 b61) (neg2 b174)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b11 : v 11 := u3x2 h.g23.c2044 (neg2 b372) (neg2 b380)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b18 : v 18 := u6x1 (d4603 v h) (neg2 b31) b146 b33 (neg2 b61) (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b311 : ¬ v 311 := u3x1 h.g39.c3451 (neg2 b613) b39
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b281 : ¬ v 281 := u3x1 h.g39.c3446 (neg2 b613) b34
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b40 : ¬ v 40 := u4x3 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b38)
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b107 : ¬ v 107 := u2x0 h.g7.c648 (neg2 b85)
  have b557 : ¬ v 557 := u3x0 h.g33.c2857 (neg2 b317) b40
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b3 : v 3 := u6x0 h.g7.c656 b105 b106 b107 b108 b109
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14)
  exact u14x14 (d4392 v h) b16 b583 b555 b10 b585 b557 b441 b439 b584 b556 b34 b440 b251 b250

theorem d4616 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 614 ∨ v 567 ∨ ¬ v 13 ∨ ¬ v 2 ∨ v 156 ∨ v 151 ∨ v 146 ∨ ¬ v 15 ∨ ¬ v 476 ∨ v 251 ∨ v 568 ∨ v 435 ∨ ¬ v 17 ∨ v 33 ∨ ¬ v 61 ∨ v 109 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b18 : v 18 := u6x1 (d4603 v h) (neg2 b31) b146 b33 (neg2 b61) (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b88 : ¬ v 88 := u2x1 h.g8.c690 (neg2 b122)
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b311 : v 311 := u2x1 h.g34.c2983 (neg2 b569)
  have b107 : ¬ v 107 := u2x0 h.g7.c648 (neg2 b85)
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b3 : v 3 := u6x0 h.g7.c656 b105 b106 b107 b108 b109
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4617 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 13 ∨ ¬ v 372 ∨ ¬ v 15 ∨ v 540 ∨ v 568 ∨ ¬ v 508 ∨ v 355 ∨ v 435 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 109 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b23 : ¬ v 23 := u5x0 (d4613 v h) b25 b33 (neg2 b61) (neg2 b174)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b613 : ¬ v 613 := u16x0 (d4615 v h) b1 (neg2 b13) (neg2 b372) (neg2 b15) b540 b568 (neg2 b508) b355 b435 (neg2 b17) (neg2 b84) b33 (neg2 b61) b109 (neg2 b174)
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b30 : v 30 := u18x0 (d4616 v h) (neg2 b614) b567 (neg2 b13) (neg2 b2) b156 b151 b146 (neg2 b15) (neg2 b476) b251 b568 b435 (neg2 b17) b33 (neg2 b61) b109 (neg2 b174)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b11 : v 11 := u3x2 h.g23.c2044 (neg2 b372) (neg2 b380)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b305 : v 305 := u2x1 h.g31.c2686 (neg2 b541)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b10 : ¬ v 10 := u4x0 h.g2.c219 (neg2 b12) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4618 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 83 ∨ ¬ v 381 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 61 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b323 : ¬ v 323 := u8x0 (d4612 v h) b325 (neg2 b17) (neg2 b84) b33 (neg2 b61) b9 (neg2 b174)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b23 : ¬ v 23 := u5x0 (d4613 v h) b25 b33 (neg2 b61) (neg2 b174)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b374 : ¬ v 374 := u8x0 (d4609 v h) (neg2 b63) (neg2 b17) (neg2 b84) b33 (neg2 b61) b9 (neg2 b174)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b13 : v 13 := u3x2 h.g23.c2045 (neg2 b372) (neg2 b381)
  have b1 : v 1 := u15x0 (d4617 v h) (neg2 b13) (neg2 b372) (neg2 b15) b540 b568 (neg2 b508) b355 b435 (neg2 b17) (neg2 b84) b33 (neg2 b61) b109 (neg2 b174)
  have b147 : v 147 := u8x3 (d4607 v h) b78 (neg2 b1) b148 (neg2 b17) b142 b145 (neg2 b174)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 h.g8.c684 b25 b115 b116 b117 b118 b119

theorem d4619 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 302 ∨ v 33 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b82 : ¬ v 82 := u4x0 (d4570 v h) b275 b9 (neg2 b174)
  exact u2x2 h.g17.c1484 (neg2 b301) b82

theorem d4620 (v : Nat → Prop) (h : Inputs v) : v 510 ∨ ¬ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : ¬ v 510 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b23 : ¬ v 23 := u5x0 (d4613 v h) b25 b33 (neg2 b61) (neg2 b174)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b509 : ¬ v 509 := u5x0 (d4619 v h) b302 b33 b9 (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b83 : v 83 := u9x1 (d4618 v h) (neg2 b508) (neg2 b381) (neg2 b17) (neg2 b84) b33 (neg2 b61) b9 (neg2 b174)
  have b374 : ¬ v 374 := u8x0 (d4609 v h) (neg2 b63) (neg2 b17) (neg2 b84) b33 (neg2 b61) b9 (neg2 b174)
  have b372 : ¬ v 372 := u2x0 h.g23.c2039 (neg2 b83)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b275 : ¬ v 275 := u8x2 (d4101 v h) b33 (neg2 b379) (neg2 b371) b37 b510 (neg2 b323) b9
  have b7 : v 7 := u9x1 (d4096 v h) b275 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b5 : v 5 := u9x5 (d4124 v h) b275 b395 b396 b388 b387 b9 (neg2 b27) (neg2 b29)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4621 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 350 ∨ v 33 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b275 : ¬ v 275 := u4x1 (d4597 v h) b33 b614 (neg2 b174)
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b372 : ¬ v 372 := u2x0 h.g23.c2039 (neg2 b83)
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4622 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 275 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b7 : v 7 := u9x1 (d4096 v h) b275 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b5 : v 5 := u9x5 (d4124 v h) b275 b395 b396 b388 b387 b9 (neg2 b27) (neg2 b29)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4624 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 323 ∨ v 325 ∨ ¬ v 84 ∨ v 328 ∨ v 324 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d4626 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  exact u4x4 (d4521 v h) (neg2 b136) b69 b68 b67

theorem d4627 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 63 ∨ ¬ v 61 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b6 : v 6 := u3x2 h.g34.c3019 (neg2 b572) (neg2 b61)
  have b10 : v 10 := u3x2 h.g34.c3021 (neg2 b572) (neg2 b63)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d4628 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b571 : v 571 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b3 : v 3 := u3x2 h.g34.c3008 (neg2 b571) (neg2 b371)
  have b16 : v 16 := u3x2 h.g34.c3014 (neg2 b571) (neg2 b382)
  exact u4x4 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3) (neg2 b16)

theorem d4629 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ v 412 ∨ ¬ v 1 ∨ ¬ v 317 ∨ ¬ v 375 ∨ ¬ v 15 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b574 : v 574 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b3 : v 3 := u3x2 h.g34.c3033 (neg2 b574) (neg2 b323)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d4630 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 605 ∨ ¬ v 613 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b605 : v 605 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : v 39 := u3x2 h.g39.c3451 (neg2 b613) (neg2 b311)
  have b23 : v 23 := u3x2 h.g38.c3369 (neg2 b605) (neg2 b311)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4631 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 183 ∨ v 573 ∨ ¬ v 1 ∨ ¬ v 317 ∨ ¬ v 375 ∨ v 572 ∨ ¬ v 15 ∨ ¬ v 62 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b573 : ¬ v 573 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b571 : ¬ v 571 := u4x0 (d4628 v h) (neg2 b1) (neg2 b15) (neg2 b174)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b412 : ¬ v 412 := u3x0 h.g24.c2177 (neg2 b62) b8
  have b574 : ¬ v 574 := u7x0 (d4629 v h) b412 (neg2 b1) (neg2 b317) (neg2 b375) (neg2 b15) (neg2 b382)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  exact u2x2 h.g11.c945 (neg2 b184) b16

theorem d4632 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 325 ∨ ¬ v 15 ∨ ¬ v 62 ∨ v 251 ∨ ¬ v 63 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b1 : v 1 := u7x0 (d4624 v h) (neg2 b323) b325 (neg2 b84) b328 b324 (neg2 b91)
  have b571 : ¬ v 571 := u4x0 (d4628 v h) (neg2 b1) (neg2 b15) (neg2 b174)
  have b311 : ¬ v 311 := u4x0 (d4630 v h) (neg2 b605) (neg2 b613) (neg2 b174)
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b10 : ¬ v 10 := u11x0 (d4631 v h) b183 b573 (neg2 b1) (neg2 b317) (neg2 b375) b572 (neg2 b15) (neg2 b62) (neg2 b444) (neg2 b174)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b574 : ¬ v 574 := u7x0 (d4629 v h) b412 (neg2 b1) (neg2 b317) (neg2 b375) (neg2 b15) (neg2 b382)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4634 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 321 ∨ v 184 ∨ ¬ v 137 ∨ ¬ v 372 ∨ ¬ v 15 ∨ ¬ v 476 ∨ v 142 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b321 : v 321 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  have b24 : ¬ v 24 := u9x1 (d4604 v h) (neg2 b372) (neg2 b15) (neg2 b476) b25 b142 b33 (neg2 b61) (neg2 b174)
  have b93 : v 93 := u2x1 h.g10.c940 (neg2 b183)
  exact u3x3 h.g18.c1639 (neg2 b321) (neg2 b93) b24

theorem d4635 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 137 ∨ v 585 ∨ ¬ v 317 ∨ ¬ v 372 ∨ v 319 ∨ ¬ v 15 ∨ ¬ v 476 ∨ v 251 ∨ ¬ v 63 ∨ v 142 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b585 : ¬ v 585 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b321 : v 321 := u5x1 (d4238 v h) b320 b319 b318 (neg2 b317)
  have b10 : ¬ v 10 := u11x0 (d4634 v h) (neg2 b321) b184 (neg2 b137) (neg2 b372) (neg2 b15) (neg2 b476) b142 b33 (neg2 b444) (neg2 b174)
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b586 : v 586 := u5x4 h.g35.c3122 (neg2 b95) b583 b584 b585
  have b40 : v 40 := u3x2 h.g18.c1641 (neg2 b321) (neg2 b95)
  have b34 : v 34 := u3x2 h.g36.c3157 (neg2 b586) (neg2 b329)
  exact u4x4 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34) (neg2 b40)

theorem d4638 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 16 ∨ ¬ v 85 ∨ ¬ v 15 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b362 : v 362 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g22.c1957 (neg2 b362) (neg2 b85)
  have b13 : v 13 := u3x2 h.g22.c1956 (neg2 b362) (neg2 b84)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d4639 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b23 : v 23 := u3x2 h.g22.c1973 (neg2 b364) (neg2 b100)
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4640 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 13 ∨ ¬ v 90 ∨ ¬ v 359 ∨ ¬ v 2 ∨ v 151 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b25 : v 25 := u5x1 (d4613 v h) (neg2 b23) b33 (neg2 b61) (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3393 (neg2 b381) b31
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b305 : ¬ v 305 := u3x1 h.g38.c3409 (neg2 b609) b30
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b563 : v 563 := u4x2 (d4243 v h) b565 (neg2 b90) b564
  have b49 : v 49 := u3x2 h.g33.c2917 (neg2 b563) (neg2 b371)
  have b50 : v 50 := u3x2 h.g33.c2918 (neg2 b563) (neg2 b376)
  exact u4x4 h.g5.c477 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d4641 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 613 ∨ ¬ v 2 ∨ v 151 ∨ v 361 ∨ ¬ v 15 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b364 : ¬ v 364 := u2x0 (d4639 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  have b90 : v 90 := u2x1 h.g22.c1955 (neg2 b362)
  have b13 : v 13 := u3x2 h.g22.c1956 (neg2 b362) (neg2 b84)
  have b23 : ¬ v 23 := u10x0 (d4640 v h) (neg2 b13) (neg2 b90) (neg2 b359) (neg2 b2) b151 (neg2 b476) b33 (neg2 b444) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b305 : ¬ v 305 := u3x1 h.g39.c3450 (neg2 b613) b38
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b565 : ¬ v 565 := u2x0 h.g33.c2933 b305
  have b563 : v 563 := u4x2 (d4243 v h) b565 (neg2 b90) b564
  have b55 : v 55 := u3x2 h.g33.c2922 (neg2 b563) (neg2 b381)
  have b56 : v 56 := u3x2 h.g33.c2923 (neg2 b563) (neg2 b382)
  exact u4x4 h.g2.c168 (neg2 b13) (neg2 b15) (neg2 b55) (neg2 b56)

theorem d4642 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 574 ∨ v 570 ∨ ¬ v 317 ∨ v 573 ∨ ¬ v 372 ∨ v 319 ∨ ¬ v 15 ∨ ¬ v 476 ∨ v 251 ∨ v 568 ∨ ¬ v 63 ∨ v 142 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inl z))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b573 : ¬ v 573 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b567 : v 567 := u5x1 h.g33.c2958 (neg2 b91) b568 b569 b570
  have b1 : v 1 := u3x2 h.g34.c2967 (neg2 b567) (neg2 b371)
  have b571 : ¬ v 571 := u4x0 (d4628 v h) (neg2 b1) (neg2 b15) (neg2 b174)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b16 : v 16 := u14x0 (d4635 v h) (neg2 b137) b585 (neg2 b317) (neg2 b372) b319 (neg2 b15) (neg2 b476) b251 (neg2 b63) b142 b33 (neg2 b444) (neg2 b174)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  exact u4x4 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3) (neg2 b16)

theorem d4643 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ v 573 ∨ ¬ v 372 ∨ v 361 ∨ v 319 ∨ ¬ v 15 ∨ v 540 ∨ v 568 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b573 : ¬ v 573 := fun z => rejected (Or.inr (Or.inl z))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b359 : ¬ v 359 := u12x0 (d4641 v h) (neg2 b613) (neg2 b2) b151 b361 (neg2 b15) (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b311 : v 311 := u16x0 (d4642 v h) b574 b570 (neg2 b317) b573 (neg2 b372) b319 (neg2 b15) (neg2 b476) b251 b568 (neg2 b63) b142 b33 (neg2 b444) (neg2 b174)
  have b39 : v 39 := u3x2 h.g39.c3451 (neg2 b613) (neg2 b311)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b609 : ¬ v 609 := u3x0 h.g38.c3410 (neg2 b311) b31
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b607 : ¬ v 607 := u3x0 h.g38.c3393 (neg2 b381) b31
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b305 : ¬ v 305 := u3x1 h.g39.c3450 (neg2 b613) b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b539 : v 539 := u5x1 h.g30.c2661 (neg2 b84) b540 b541 b542
  exact u3x3 h.g30.c2670 (neg2 b539) (neg2 b371) b1

theorem d4644 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 311 ∨ ¬ v 614 ∨ v 313 ∨ ¬ v 15 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b89 : v 89 := u2x1 h.g18.c1583 (neg2 b314)
  have b13 : v 13 := u3x2 h.g18.c1584 (neg2 b314) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b562 : ¬ v 562 := u2x0 h.g33.c2900 b353
  have b559 : v 559 := u4x2 (d4242 v h) (neg2 b89) b562 b560
  have b48 : v 48 := u3x2 h.g33.c2881 (neg2 b559) (neg2 b382)
  have b47 : v 47 := u3x2 h.g33.c2880 (neg2 b559) (neg2 b381)
  exact u4x4 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b47) (neg2 b48)

theorem d4645 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 359 ∨ ¬ v 614 ∨ v 573 ∨ ¬ v 372 ∨ v 319 ∨ v 313 ∨ ¬ v 15 ∨ v 568 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b573 : ¬ v 573 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b311 : v 311 := u16x0 (d4642 v h) b574 b570 (neg2 b317) b573 (neg2 b372) b319 (neg2 b15) (neg2 b476) b251 b568 (neg2 b63) b142 b33 (neg2 b444) (neg2 b174)
  have b23 : v 23 := u10x0 (d4644 v h) (neg2 b311) (neg2 b614) b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) (neg2 b444) (neg2 b174)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b13 : v 13 := u3x2 h.g18.c1584 (neg2 b314) (neg2 b84)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b571 : v 571 := u5x1 h.g34.c2999 (neg2 b92) b572 b573 b574
  exact u3x3 h.g34.c3009 (neg2 b571) (neg2 b376) b4

theorem d4646 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 606 ∨ ¬ v 614 ∨ ¬ v 2 ∨ v 146 ∨ v 313 ∨ ¬ v 15 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b23 : v 23 := u10x0 (d4644 v h) (neg2 b311) (neg2 b614) b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) (neg2 b444) (neg2 b174)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b13 : v 13 := u3x2 h.g18.c1584 (neg2 b314) (neg2 b84)
  have b88 : ¬ v 88 := u3x1 h.g18.c1588 (neg2 b314) b39
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g38.c3372 (neg2 b606) b18
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b10 : ¬ v 10 := u4x0 h.g2.c192 (neg2 b14) (neg2 b21) (neg2 b23)
  have b16 : ¬ v 16 := u4x3 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4647 (v : Nat → Prop) (h : Inputs v) : v 359 ∨ ¬ v 614 ∨ v 573 ∨ ¬ v 372 ∨ v 319 ∨ v 313 ∨ ¬ v 15 ∨ v 568 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : ¬ v 359 := fun z => rejected (Or.inl z)
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b573 : ¬ v 573 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b317 : ¬ v 317 := u15x0 (d4645 v h) b359 (neg2 b614) b573 (neg2 b372) b319 b313 (neg2 b15) b568 (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b311 : ¬ v 311 := u13x0 (d4646 v h) (neg2 b606) (neg2 b614) (neg2 b2) b146 b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b567 : v 567 := u5x1 h.g33.c2958 (neg2 b91) b568 b569 b570
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b1 : v 1 := u3x2 h.g34.c2967 (neg2 b567) (neg2 b371)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b571 : ¬ v 571 := u4x0 (d4628 v h) (neg2 b1) (neg2 b15) (neg2 b174)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d4648 (v : Nat → Prop) (h : Inputs v) : v 573 ∨ ¬ v 372 ∨ v 361 ∨ v 319 ∨ v 313 ∨ ¬ v 15 ∨ v 540 ∨ v 568 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b573 : ¬ v 573 := fun z => rejected (Or.inl z)
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b364 : ¬ v 364 := u2x0 (d4639 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b613 : ¬ v 613 := u14x0 (d4643 v h) b573 (neg2 b372) b361 b319 (neg2 b15) b540 b568 (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b359 : v 359 := u14x0 (d4647 v h) (neg2 b614) b573 (neg2 b372) b319 b313 (neg2 b15) b568 (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b13 : v 13 := u3x2 h.g22.c1956 (neg2 b362) (neg2 b84)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b606 : ¬ v 606 := u3x0 h.g38.c3377 (neg2 b359) b23
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b317 : v 317 := u2x1 h.g38.c3362 (neg2 b605)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b85 : ¬ v 85 := u5x2 (d4638 v h) (neg2 b362) (neg2 b16) (neg2 b15) (neg2 b84)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  exact u6x6 h.g9.c808 b18 b145 b146 b147 b148 b149

theorem d4649 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 573 ∨ ¬ v 2 ∨ v 156 ∨ v 151 ∨ v 146 ∨ v 313 ∨ ¬ v 15 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b573 : v 573 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b311 : v 311 := u2x1 h.g34.c3024 (neg2 b573)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : v 23 := u10x0 (d4644 v h) (neg2 b311) (neg2 b614) b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) (neg2 b444) (neg2 b174)
  have b606 : ¬ v 606 := u13x1 (d4646 v h) (neg2 b311) (neg2 b614) (neg2 b2) b146 b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b317 : v 317 := u2x1 h.g38.c3362 (neg2 b605)
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b16 : v 16 := u3x2 h.g34.c3031 (neg2 b573) (neg2 b317)
  have b13 : v 13 := u3x2 h.g18.c1584 (neg2 b314) (neg2 b84)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b14 : ¬ v 14 := u4x2 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b16)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b85 : ¬ v 85 := u3x1 h.g18.c1585 (neg2 b314) b14
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d4650 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b509 : ¬ v 509 := u5x0 (d4619 v h) b302 b33 b9 (neg2 b174)
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b347 : ¬ v 347 := u5x0 (d4621 v h) b350 b33 b9 (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b17 : ¬ v 17 := u7x1 (d4620 v h) b510 (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b82 : ¬ v 82 := u4x0 (d4570 v h) b275 b9 (neg2 b174)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b83 : ¬ v 83 := u4x0 (d4622 v h) b275 b9 (neg2 b174)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b375 : ¬ v 375 := u11x0 (d4632 v h) b325 (neg2 b15) (neg2 b62) b251 (neg2 b63) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b573 : v 573 := u14x0 (d4648 v h) (neg2 b372) b361 b319 b313 (neg2 b15) b540 b568 (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b311 : v 311 := u2x1 h.g34.c3024 (neg2 b573)
  have b614 : ¬ v 614 := u14x0 (d4649 v h) (neg2 b573) (neg2 b2) b156 b151 b146 b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b39 : v 39 := u3x2 h.g39.c3451 (neg2 b613) (neg2 b311)
  have b16 : v 16 := u3x2 h.g34.c3031 (neg2 b573) (neg2 b317)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b13 : v 13 := u3x2 h.g18.c1584 (neg2 b314) (neg2 b84)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b14 : ¬ v 14 := u4x2 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b16)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b85 : ¬ v 85 := u3x1 h.g18.c1585 (neg2 b314) b14
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  exact u6x6 h.g9.c808 b18 b145 b146 b147 b148 b149

theorem d4652 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 606 ∨ ¬ v 614 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b23 : v 23 := u3x2 h.g38.c3377 (neg2 b606) (neg2 b359)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4653 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ ¬ v 16 ∨ v 574 ∨ v 570 ∨ v 572 ∨ ¬ v 15 ∨ v 568 ∨ v 135 ∨ v 71 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b567 : v 567 := u5x1 h.g33.c2958 (neg2 b91) b568 b569 b570
  have b1 : v 1 := u3x2 h.g34.c2967 (neg2 b567) (neg2 b371)
  have b571 : ¬ v 571 := u4x0 (d4628 v h) (neg2 b1) (neg2 b15) (neg2 b174)
  have b3 : ¬ v 3 := u4x2 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b16)
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d4654 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 2 ∨ v 313 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b275 : v 275 := u6x0 (d4650 v h) (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b347 : ¬ v 347 := u5x0 (d4621 v h) b350 b33 b9 (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b17 : ¬ v 17 := u7x1 (d4620 v h) b510 (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b359 : ¬ v 359 := u4x0 (d4652 v h) (neg2 b606) (neg2 b614) (neg2 b174)
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b509 : ¬ v 509 := u5x0 (d4619 v h) b302 b33 b9 (neg2 b174)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b23 : v 23 := u10x0 (d4644 v h) (neg2 b311) (neg2 b614) b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) (neg2 b444) (neg2 b174)
  have b146 : v 146 := u13x4 (d4646 v h) (neg2 b311) (neg2 b606) (neg2 b614) (neg2 b2) b313 (neg2 b15) (neg2 b508) b17 (neg2 b84) b33 (neg2 b444) (neg2 b174)
  have b25 : v 25 := u5x1 (d4613 v h) (neg2 b23) b33 (neg2 b61) (neg2 b174)
  have b78 : v 78 := u2x1 h.g9.c797 (neg2 b146)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b567 : ¬ v 567 := u2x0 h.g33.c2961 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b1 : v 1 := u3x2 h.g34.c2984 (neg2 b569) (neg2 b275)
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d4655 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 253 ∨ v 183 ∨ v 574 ∨ v 570 ∨ v 572 ∨ ¬ v 15 ∨ v 251 ∨ v 568 ∨ ¬ v 444 ∨ v 71 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b16 : ¬ v 16 := u10x1 (d4653 v h) b311 b574 b570 b572 (neg2 b15) b568 b135 b71 (neg2 b174)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b571 : ¬ v 571 := u3x0 h.g34.c3014 (neg2 b382) b16
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b6 : v 6 := u6x0 h.g11.c946 b180 b181 b182 b183 b184
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d4656 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 135 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b136 : ¬ v 136 := u2x0 (d4626 v h) (neg2 b174)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b67 : ¬ v 67 := u2x0 (d4546 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b137 : ¬ v 137 := u4x0 (d4333 v h) b2 b68 b67
  have b138 : ¬ v 138 := u3x0 h.g9.c768 (neg2 b91) b2
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d4657 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 33 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b583 : ¬ v 583 := u3x0 h.g35.c3131 (neg2 b371) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b275 : v 275 := u6x0 (d4650 v h) (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b509 : ¬ v 509 := u5x0 (d4619 v h) b302 b33 b9 (neg2 b174)
  have b347 : ¬ v 347 := u5x0 (d4621 v h) b350 b33 b9 (neg2 b174)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b585 : ¬ v 585 := u3x0 h.g36.c3148 (neg2 b275) b33
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b512 : v 512 := u5x2 h.g29.c2586 b33 b511 b513 b514
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b17 : ¬ v 17 := u7x1 (d4620 v h) b510 (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b63 : v 63 := u2x1 h.g29.c2578 (neg2 b512)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b577 : ¬ v 577 := u3x0 h.g35.c3066 (neg2 b275) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b359 : ¬ v 359 := u4x0 (d4652 v h) (neg2 b606) (neg2 b614) (neg2 b174)
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b311 : v 311 := u12x0 (d4655 v h) b253 b183 b574 b570 b572 (neg2 b15) b251 b568 (neg2 b444) b71 (neg2 b174)
  have b313 : v 313 := u8x2 (d4654 v h) (neg2 b311) (neg2 b2) (neg2 b84) b33 (neg2 b444) b9 (neg2 b174)
  have b82 : v 82 := u2x1 h.g18.c1575 (neg2 b313)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b378 : v 378 := u2x0 h.g27.c2407 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d4658 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b84 : ¬ v 84 := u5x0 (d4657 v h) b33 (neg2 b444) b9 (neg2 b174)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d4659 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 33 ∨ v 115 ∨ v 110 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  exact u6x6 (d4599 v h) (neg2 b33) b117 b112 b115 b110 (neg2 b174)

theorem d4660 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 22 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b275 : v 275 := u4x1 (d4570 v h) (neg2 b82) b9 (neg2 b174)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b353 : ¬ v 353 := u3x1 h.g38.c3376 (neg2 b606) b22
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  exact u6x6 (d4606 v h) b1 b542 (neg2 b275) b540 (neg2 b84) (neg2 b371)

theorem d4661 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 323 ∨ v 112 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b117 : v 117 := u6x1 (d4599 v h) (neg2 b33) b112 b115 b110 (neg2 b174)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b78 : v 78 := u2x1 h.g9.c825 (neg2 b156)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  exact u9x9 (d4099 v h) b323 b5 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)

theorem d4662 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ v 112 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b117 : v 117 := u6x1 (d4599 v h) (neg2 b33) b112 b115 b110 (neg2 b174)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b82 : ¬ v 82 := u5x0 (d4660 v h) b22 (neg2 b444) b9 (neg2 b174)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b611 : ¬ v 611 := u3x0 h.g39.c3433 (neg2 b380) b38
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b93 : ¬ v 93 := u2x1 h.g7.c665 (neg2 b113)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b353 : ¬ v 353 := u3x1 h.g38.c3376 (neg2 b606) b22
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b1 : ¬ v 1 := u6x0 (d4661 v h) b323 b112 (neg2 b444) b9 (neg2 b174)
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b275 : ¬ v 275 := u6x2 (d4606 v h) b1 b542 b540 (neg2 b84) (neg2 b371)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b305 : v 305 := u2x1 h.g31.c2686 (neg2 b541)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b613 : ¬ v 613 := u3x0 h.g39.c3450 (neg2 b305) b38
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b81 : ¬ v 81 := u2x1 h.g23.c2037 (neg2 b372)
  have b379 : ¬ v 379 := u3x1 h.g23.c2043 (neg2 b372) b9
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b95 : ¬ v 95 := u3x1 h.g17.c1550 (neg2 b309) b38
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b568 : ¬ v 568 := u3x0 h.g34.c2978 (neg2 b61) b5
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b311 : v 311 := u12x0 (d4655 v h) b253 b183 b574 b570 b572 (neg2 b15) b251 b568 (neg2 b444) b71 (neg2 b174)
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  have b13 : v 13 := u3x2 h.g31.c2692 (neg2 b541) (neg2 b311)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g38.c3372 (neg2 b606) b18
  have b14 : v 14 := u3x2 h.g18.c1585 (neg2 b314) (neg2 b85)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  exact u5x5 h.g25.c2252 b12 b431 b432 b433 b434

theorem d4663 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 112 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u4x3 h.g42.c3898 (neg2 b174) (neg2 b244) (neg2 b444)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b117 : v 117 := u6x1 (d4599 v h) (neg2 b33) b112 b115 b110 (neg2 b174)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b82 : ¬ v 82 := u5x0 (d4660 v h) b22 (neg2 b444) b9 (neg2 b174)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b606 : ¬ v 606 := u5x0 (d4662 v h) b112 (neg2 b444) b9 (neg2 b174)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b275 : ¬ v 275 := u3x1 h.g38.c3363 (neg2 b605) b17
  have b83 : ¬ v 83 := u4x0 (d4622 v h) b275 b9 (neg2 b174)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b305 : ¬ v 305 := u3x1 h.g38.c3368 (neg2 b605) b22
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b1 : ¬ v 1 := u6x0 (d4661 v h) b323 b112 (neg2 b444) b9 (neg2 b174)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b11 : v 11 := u5x0 h.g24.c2126 b399 b400 b401 b402
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b281 : ¬ v 281 := u3x1 h.g38.c3364 (neg2 b605) b18
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b10 : ¬ v 10 := u4x0 h.g2.c219 (neg2 b12) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4664 (v : Nat → Prop) (h : Inputs v) : v 112 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : ¬ v 112 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b117 : v 117 := u6x1 (d4599 v h) (neg2 b33) b112 b115 b110 (neg2 b174)
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b606 : ¬ v 606 := u5x0 (d4662 v h) b112 (neg2 b444) b9 (neg2 b174)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b275 : ¬ v 275 := u3x1 h.g38.c3363 (neg2 b605) b17
  have b83 : ¬ v 83 := u4x0 (d4622 v h) b275 b9 (neg2 b174)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b323 : v 323 := u5x0 (d4663 v h) b112 (neg2 b444) b9 (neg2 b174)
  have b1 : v 1 := u7x0 (d4624 v h) (neg2 b323) b325 (neg2 b84) b328 b324 (neg2 b91)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b78 : ¬ v 78 := u5x0 (d4610 v h) b7 b275 b9 (neg2 b174)
  exact u2x2 h.g9.c825 (neg2 b156) b78

theorem d4665 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b112 : v 112 := u4x0 (d4664 v h) (neg2 b444) b9 (neg2 b174)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b275 : ¬ v 275 := u3x1 h.g38.c3363 (neg2 b605) b17
  have b83 : ¬ v 83 := u4x0 (d4622 v h) b275 b9 (neg2 b174)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b1 : v 1 := u7x0 (d4624 v h) (neg2 b323) b325 (neg2 b84) b328 b324 (neg2 b91)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b78 : ¬ v 78 := u5x0 (d4610 v h) b7 b275 b9 (neg2 b174)
  exact u2x2 h.g9.c825 (neg2 b156) b78

theorem d4666 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b323 : ¬ v 323 := u4x0 (d4665 v h) (neg2 b444) b9 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b112 : v 112 := u4x0 (d4664 v h) (neg2 b444) b9 (neg2 b174)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b34 : ¬ v 34 := u4x3 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b78 : v 78 := u2x1 h.g9.c825 (neg2 b156)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  exact u9x9 (d4099 v h) b323 b5 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)

theorem d4667 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b1 : ¬ v 1 := u4x0 (d4666 v h) (neg2 b444) b9 (neg2 b174)
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b323 : ¬ v 323 := u4x0 (d4665 v h) (neg2 b444) b9 (neg2 b174)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b112 : v 112 := u4x0 (d4664 v h) (neg2 b444) b9 (neg2 b174)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b62 : v 62 := u5x3 (d4555 v h) (neg2 b275) b608 b25 (neg2 b174)
  have b541 : ¬ v 541 := u3x0 h.g31.c2687 (neg2 b275) b1
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u2x2 h.g31.c2694 (neg2 b542) b353

theorem d4668 (v : Nat → Prop) (h : Inputs v) : v 395 ∨ ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b395 : ¬ v 395 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b112 : v 112 := u4x0 (d4664 v h) (neg2 b444) b9 (neg2 b174)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b78 : ¬ v 78 := u4x0 (d4667 v h) (neg2 b444) b9 (neg2 b174)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b1 : ¬ v 1 := u4x0 (d4666 v h) (neg2 b444) b9 (neg2 b174)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b323 : ¬ v 323 := u4x0 (d4665 v h) (neg2 b444) b9 (neg2 b174)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b387 : v 387 := u9x5 (d4099 v h) b323 b5 b395 b396 b388 b9 (neg2 b29) (neg2 b27)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b377 : ¬ v 377 := u2x1 h.g23.c2084 (neg2 b387)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b277 : v 277 := u6x2 h.g14.c1288 (neg2 b275) b276 b278 b279 b280
  exact u2x2 h.g15.c1304 (neg2 b277) b82

theorem d4669 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b106 : ¬ v 106 := u2x0 h.g7.c645 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b105 : ¬ v 105 := u2x0 h.g7.c644 (neg2 b72)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b33 : v 33 := u4x0 (d4658 v h) (neg2 b444) b9 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b112 : v 112 := u4x0 (d4664 v h) (neg2 b444) b9 (neg2 b174)
  have b86 : ¬ v 86 := u2x1 h.g7.c662 (neg2 b112)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b403 : ¬ v 403 := u2x0 h.g24.c2128 (neg2 b381)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b323 : ¬ v 323 := u4x0 (d4665 v h) (neg2 b444) b9 (neg2 b174)
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b1 : ¬ v 1 := u4x0 (d4666 v h) (neg2 b444) b9 (neg2 b174)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b78 : ¬ v 78 := u4x0 (d4667 v h) (neg2 b444) b9 (neg2 b174)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b15 : v 15 := u10x4 (d4048 v h) b5 (neg2 b382) b540 b373 b19 (neg2 b100) b178 (neg2 b84) b175
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b183 : ¬ v 183 := u2x0 h.g10.c941 (neg2 b92)
  have b107 : ¬ v 107 := u2x0 h.g7.c648 (neg2 b85)
  have b3 : v 3 := u6x0 h.g7.c656 b105 b106 b107 b108 b109
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b395 : v 395 := u4x0 (d4668 v h) (neg2 b444) b9 (neg2 b174)
  have b379 : ¬ v 379 := u2x1 h.g23.c2106 (neg2 b395)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d4670 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 63 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b33 : ¬ v 33 := u5x1 (d4659 v h) b84 b115 b110 (neg2 b174)
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d4671 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b443 : ¬ v 443 := u3x0 (d4602 v h) b9 (neg2 b174)
  have b446 : ¬ v 446 := u3x0 (d4600 v h) b9 (neg2 b174)
  have b444 : ¬ v 444 := u3x0 (d4669 v h) b9 (neg2 b174)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b508 : ¬ v 508 := u4x3 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b445)
  have b507 : ¬ v 507 := u4x3 h.g42.c3899 (neg2 b174) (neg2 b244) (neg2 b445)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d4672 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 445 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b508 : ¬ v 508 := u4x3 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b445)
  have b507 : ¬ v 507 := u4x3 h.g42.c3899 (neg2 b174) (neg2 b244) (neg2 b445)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d4673 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b446 : ¬ v 446 := u3x0 (d4600 v h) b9 (neg2 b174)
  have b443 : ¬ v 443 := u3x0 (d4602 v h) b9 (neg2 b174)
  have b444 : ¬ v 444 := u3x0 (d4669 v h) b9 (neg2 b174)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b507 : ¬ v 507 := u4x3 h.g42.c3899 (neg2 b174) (neg2 b244) (neg2 b445)
  have b508 : ¬ v 508 := u4x3 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b445)
  have b476 : ¬ v 476 := u4x3 h.g41.c3861 (neg2 b174) (neg2 b209) (neg2 b445)
  have b63 : ¬ v 63 := u3x0 (d4671 v h) b9 (neg2 b174)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b397 : ¬ v 397 := u3x0 (d4672 v h) (neg2 b445) (neg2 b174)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b478 : ¬ v 478 := u4x2 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b509)
  have b613 : ¬ v 613 := u3x0 h.g39.c3449 (neg2 b299) b37
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d4674 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b291 : ¬ v 291 := u3x0 h.g16.c1410 (neg2 b91) b5
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b80 : ¬ v 80 := u2x1 h.g23.c2036 (neg2 b372)
  have b82 : ¬ v 82 := u2x1 h.g23.c2038 (neg2 b372)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  exact u3x3 h.g16.c1403 (neg2 b290) (neg2 b84) b5

theorem d4675 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 365 ∨ v 440 ∨ ¬ v 15 ∨ v 18 ∨ v 180 ∨ v 181 ∨ v 576 ∨ v 548 ∨ v 575 ∨ v 547 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  have b281 : v 281 := u2x1 h.g25.c2268 (neg2 b441)
  have b577 : ¬ v 577 := u3x0 h.g35.c3067 (neg2 b281) b18
  have b549 : ¬ v 549 := u3x0 h.g32.c2770 (neg2 b281) b18
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b86 : ¬ v 86 := u5x0 h.g31.c2743 b547 b548 b549 b550
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  exact u6x6 h.g11.c946 b6 b180 b181 b182 b183 b184

theorem d4676 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 411 ∨ ¬ v 444 ∨ ¬ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b3 : v 3 := u3x2 h.g24.c2166 (neg2 b411) (neg2 b371)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  exact u2x2 h.g33.c2950 b381 b65

theorem d4677 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ ¬ v 33 ∨ ¬ v 509 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b446 : ¬ v 446 := u4x2 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b509)
  have b287 : ¬ v 287 := u3x0 (d4674 v h) (neg2 b33) (neg2 b174)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b15 : v 15 := u10x4 (d4048 v h) b5 (neg2 b382) b540 b373 b19 (neg2 b100) b178 (neg2 b84) b175
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b568 : ¬ v 568 := u3x0 h.g34.c2978 (neg2 b61) b5
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b547 : ¬ v 547 := u3x0 h.g31.c2752 (neg2 b371) b17
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b98 : ¬ v 98 := u3x1 h.g10.c913 (neg2 b174) b5
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  have b329 : ¬ v 329 := u3x1 h.g38.c3372 (neg2 b606) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b10 : ¬ v 10 := u12x0 (d4675 v h) (neg2 b365) b440 (neg2 b15) b18 b180 b181 b576 b548 b575 b547 (neg2 b174)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b379 : ¬ v 379 := u2x1 h.g25.c2232 (neg2 b427)
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  have b3 : v 3 := u3x2 h.g24.c2166 (neg2 b411) (neg2 b371)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b39 : ¬ v 39 := u5x0 (d4676 v h) (neg2 b411) (neg2 b444) (neg2 b33) (neg2 b174)
  have b359 : ¬ v 359 := u4x0 (d4475 v h) (neg2 b606) (neg2 b610) (neg2 b174)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  exact u10x10 (d4653 v h) b311 (neg2 b16) b574 b570 b572 (neg2 b15) b568 b135 b71 (neg2 b174)

theorem d4678 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 509 ∨ v 507 ∨ v 508 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b446 : ¬ v 446 := u4x2 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b509)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b415 : ¬ v 415 := u2x0 h.g25.c2199 (neg2 b371)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b287 : ¬ v 287 := u3x0 (d4674 v h) (neg2 b33) (neg2 b174)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b15 : v 15 := u10x4 (d4048 v h) b5 (neg2 b382) b540 b373 b19 (neg2 b100) b178 (neg2 b84) b175
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b606 : ¬ v 606 := u4x0 (d4677 v h) (neg2 b33) (neg2 b509) (neg2 b174)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b317 : v 317 := u2x1 h.g38.c3362 (neg2 b605)
  have b281 : ¬ v 281 := u3x1 h.g38.c3364 (neg2 b605) b18
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b611 : ¬ v 611 := u3x0 h.g39.c3429 (neg2 b376) b34
  have b329 : ¬ v 329 := u7x0 (d4380 v h) b611 b34 b508 b612 b507 (neg2 b174)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b3 : v 3 := u5x0 h.g25.c2208 b415 b416 b417 b418
  have b16 : v 16 := u5x0 h.g26.c2274 b439 b440 b441 b442
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d4679 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 510 ∨ v 508 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b613 : ¬ v 613 := u3x0 h.g39.c3449 (neg2 b299) b37
  have b33 : ¬ v 33 := u5x0 (d4678 v h) (neg2 b509) b507 b508 (neg2 b174)
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : ¬ v 78 := u4x0 (d4577 v h) b275 (neg2 b9) (neg2 b174)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b75 : v 75 := u4x0 (d4551 v h) b33 b375 (neg2 b174)
  have b74 : v 74 := u4x0 (d4552 v h) b33 b375 (neg2 b174)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b377 : ¬ v 377 := u3x1 h.g23.c2041 (neg2 b372) b5
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4680 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b476 : ¬ v 476 := u4x2 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b507)
  have b478 : ¬ v 478 := u4x2 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b507)
  have b477 : ¬ v 477 := u4x2 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b507)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4681 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 293 ∨ v 446 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b287 : ¬ v 287 := u3x0 (d4674 v h) (neg2 b33) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b82 : ¬ v 82 := u2x1 h.g23.c2038 (neg2 b372)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d4682 (v : Nat → Prop) (h : Inputs v) : v 478 ∨ v 476 ∨ ¬ v 510 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : ¬ v 478 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b407 : ¬ v 407 := u2x0 h.g24.c2139 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b408 : ¬ v 408 := u2x0 h.g24.c2140 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b33 : ¬ v 33 := u4x0 (d4681 v h) (neg2 b293) b446 (neg2 b174)
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b275 : ¬ v 275 := u4x1 (d4597 v h) b33 b614 (neg2 b174)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b15 : v 15 := u5x0 h.g24.c2148 b407 b408 b409 b410
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  exact u4x4 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29) (neg2 b32)

theorem d4684 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 341 ∨ v 614 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b275 : ¬ v 275 := u4x1 (d4597 v h) b33 b614 (neg2 b174)
  have b75 : v 75 := u4x0 (d4551 v h) b33 b375 (neg2 b174)
  have b74 : v 74 := u4x0 (d4552 v h) b33 b375 (neg2 b174)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : ¬ v 78 := u4x0 (d4577 v h) b275 (neg2 b9) (neg2 b174)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b377 : ¬ v 377 := u3x1 h.g23.c2041 (neg2 b372) b5
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b84 : ¬ v 84 := u3x1 h.g20.c1820 (neg2 b344) b7
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  exact u6x6 h.g7.c670 b17 b110 b111 b112 b113 b114

theorem d4685 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 614 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b33 : v 33 := u4x0 (d4684 v h) (neg2 b341) b614 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b275 : ¬ v 275 := u3x1 h.g38.c3404 (neg2 b609) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b80 : ¬ v 80 := u2x1 h.g23.c2036 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  exact u3x3 h.g20.c1820 (neg2 b344) (neg2 b84) b7

theorem d4686 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d4689 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 510 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b341 : ¬ v 341 := u3x0 (d4685 v h) b614 (neg2 b174)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b476 : v 476 := u4x1 (d4682 v h) b478 (neg2 b510) (neg2 b174)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b39 : ¬ v 39 := u4x0 (d4686 v h) (neg2 b33) (neg2 b62) (neg2 b174)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b84 : v 84 := u5x0 (d4659 v h) (neg2 b33) b115 b110 (neg2 b174)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b611 : ¬ v 611 := u3x0 h.g39.c3434 (neg2 b381) b39
  have b539 : ¬ v 539 := u3x0 h.g31.c2675 (neg2 b381) b13
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b353 : ¬ v 353 := u3x1 h.g29.c2573 (neg2 b510) b38
  have b305 : ¬ v 305 := u3x1 h.g39.c3450 (neg2 b613) b38
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d4690 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 510 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b341 : ¬ v 341 := u3x0 (d4685 v h) b614 (neg2 b174)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b476 : v 476 := u4x1 (d4682 v h) b478 (neg2 b510) (neg2 b174)
  have b445 : ¬ v 445 := u4x2 h.g41.c3861 (neg2 b174) (neg2 b209) (neg2 b476)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b39 : ¬ v 39 := u4x0 (d4686 v h) (neg2 b33) (neg2 b62) (neg2 b174)
  have b359 : ¬ v 359 := u3x1 h.g29.c2574 (neg2 b510) b39
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b23 : ¬ v 23 := u4x0 (d4689 v h) (neg2 b33) (neg2 b510) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b611 : ¬ v 611 := u3x0 h.g39.c3434 (neg2 b381) b39
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b311 : ¬ v 311 := u3x1 h.g39.c3451 (neg2 b613) b39
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b567 : ¬ v 567 := u3x0 h.g34.c2972 (neg2 b380) b11
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4691 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b341 : ¬ v 341 := u3x0 (d4685 v h) b614 (neg2 b174)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b476 : v 476 := u4x1 (d4682 v h) b478 (neg2 b510) (neg2 b174)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b445 : ¬ v 445 := u4x2 h.g41.c3861 (neg2 b174) (neg2 b209) (neg2 b476)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b33 : ¬ v 33 := u3x0 (d4690 v h) (neg2 b510) (neg2 b174)
  have b275 : ¬ v 275 := u4x1 (d4597 v h) b33 b614 (neg2 b174)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : ¬ v 78 := u4x0 (d4577 v h) b275 (neg2 b9) (neg2 b174)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b31 : ¬ v 31 := u6x0 (d4603 v h) b18 b146 b33 (neg2 b61) (neg2 b174)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b13 : v 13 := u3x2 h.g23.c2045 (neg2 b372) (neg2 b381)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  exact u7x7 (d4578 v h) b78 (neg2 b9) b142 b148 b147 b145 (neg2 b174)

theorem d4692 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 23 ∨ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b78 : v 78 := u7x0 (d4578 v h) (neg2 b9) b142 b148 b147 b145 (neg2 b174)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d4693 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 30 ∨ v 148 ∨ v 113 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b78 : v 78 := u7x0 (d4578 v h) (neg2 b9) b142 b148 b147 b145 (neg2 b174)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g38.c3417 (neg2 b610) (neg2 b353) b30

theorem d4694 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b30 : ¬ v 30 := u4x0 (d4692 v h) b23 b33 (neg2 b174)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b22 : v 22 := u5x0 (d4693 v h) b30 b148 b113 (neg2 b174)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b78 : v 78 := u7x0 (d4574 v h) (neg2 b9) b153 b142 b152 b150 (neg2 b174)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b614 : v 614 := u4x2 (d4597 v h) b33 (neg2 b275) (neg2 b174)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d4695 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b445 : ¬ v 445 := u4x2 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b508)
  have b446 : ¬ v 446 := u4x2 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b508)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b23 : v 23 := u3x0 (d4694 v h) b33 (neg2 b174)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b25 : v 25 := u5x1 (d4613 v h) (neg2 b23) b33 (neg2 b61) (neg2 b174)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b78 : v 78 := u7x0 (d4574 v h) (neg2 b9) b153 b142 b152 b150 (neg2 b174)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b275 : v 275 := u4x1 (d4577 v h) (neg2 b78) (neg2 b9) (neg2 b174)
  have b542 : v 542 := u6x1 (d4606 v h) b1 (neg2 b275) b540 (neg2 b84) (neg2 b371)
  have b570 : v 570 := u7x4 (d4563 v h) (neg2 b9) (neg2 b377) (neg2 b275) b568 (neg2 b25) (neg2 b174)
  have b359 : ¬ v 359 := u3x1 h.g31.c2700 (neg2 b542) b13
  exact u2x2 h.g34.c2991 (neg2 b570) b359

theorem d4696 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 23 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : v 33 := u2x0 (d4695 v h) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b567 : ¬ v 567 := u3x0 h.g34.c2972 (neg2 b380) b11
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b39 : ¬ v 39 := u4x0 (d4686 v h) (neg2 b33) (neg2 b62) (neg2 b174)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b372 : ¬ v 372 := u3x0 h.g23.c2045 (neg2 b381) b13
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b359 : ¬ v 359 := u4x0 (d4475 v h) (neg2 b606) (neg2 b610) (neg2 b174)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  exact u2x2 h.g34.c2983 (neg2 b569) b311

theorem d4697 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b33 : v 33 := u2x0 (d4695 v h) (neg2 b174)
  have b39 : ¬ v 39 := u4x0 (d4686 v h) (neg2 b33) (neg2 b62) (neg2 b174)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b445 : ¬ v 445 := u4x2 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b508)
  have b446 : ¬ v 446 := u4x2 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b508)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b15 : v 15 := u10x4 (d4048 v h) b5 (neg2 b382) b540 b373 b19 (neg2 b100) b178 (neg2 b84) b175
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b98 : ¬ v 98 := u3x1 h.g10.c913 (neg2 b174) b5
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b372 : ¬ v 372 := u3x0 h.g23.c2045 (neg2 b381) b13
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b93 : ¬ v 93 := u2x1 h.g7.c665 (neg2 b113)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b275 : ¬ v 275 := u3x0 (d4696 v h) (neg2 b23) (neg2 b174)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : ¬ v 78 := u4x0 (d4577 v h) b275 (neg2 b9) (neg2 b174)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b148 : v 148 := u7x3 (d4578 v h) b78 (neg2 b9) b142 b147 b145 (neg2 b174)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b311 : v 311 := u12x0 (d4655 v h) b253 b183 b574 b570 b572 (neg2 b15) b251 b568 (neg2 b444) b71 (neg2 b174)
  exact u3x3 h.g38.c3410 (neg2 b609) (neg2 b311) b31

theorem d4698 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : v 33 := u2x0 (d4695 v h) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b23 : ¬ v 23 := u2x0 (d4697 v h) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b372 : ¬ v 372 := u3x0 h.g23.c2044 (neg2 b380) b11
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b445 : ¬ v 445 := u4x2 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b508)
  have b446 : ¬ v 446 := u4x2 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b572 : ¬ v 572 := u4x0 (d4627 v h) (neg2 b63) (neg2 b61) (neg2 b174)
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b84 : v 84 := u3x0 (d4670 v h) (neg2 b63) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b15 : v 15 := u10x4 (d4048 v h) b5 (neg2 b382) b540 b373 b19 (neg2 b100) b178 (neg2 b84) b175
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b98 : ¬ v 98 := u3x1 h.g10.c913 (neg2 b174) b5
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b78 : ¬ v 78 := u4x0 (d4577 v h) b275 (neg2 b9) (neg2 b174)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b153 : v 153 := u7x2 (d4574 v h) b78 (neg2 b9) b142 b152 b150 (neg2 b174)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b183 : ¬ v 183 := u2x0 h.g10.c941 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b311 : v 311 := u12x0 (d4655 v h) b253 b183 b574 b570 b572 (neg2 b15) b251 b568 (neg2 b444) b71 (neg2 b174)
  exact u3x3 h.g38.c3369 (neg2 b605) (neg2 b311) b23

theorem d4699 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b174 : v 174 := Classical.byContradiction (fun z => rejected z)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b66 : ¬ v 66 := u2x0 (d4595 v h) (neg2 b174)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b9 : v 9 := u2x0 (d4673 v h) (neg2 b174)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b507 : ¬ v 507 := u2x0 (d4680 v h) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 (d4691 v h) (neg2 b174)
  have b508 : v 508 := u4x2 (d4679 v h) b507 b510 (neg2 b174)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b2 : v 2 := u3x0 (d4656 v h) b135 (neg2 b174)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b33 : v 33 := u2x0 (d4695 v h) (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b23 : ¬ v 23 := u2x0 (d4697 v h) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b567 : ¬ v 567 := u3x0 h.g34.c2972 (neg2 b380) b11
  have b372 : ¬ v 372 := u3x0 h.g23.c2044 (neg2 b380) b11
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b275 : v 275 := u2x0 (d4698 v h) (neg2 b174)
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b359 : ¬ v 359 := u4x0 (d4475 v h) (neg2 b606) (neg2 b610) (neg2 b174)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  exact u2x2 h.g34.c2983 (neg2 b569) b311

theorem d4709 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 138 ∨ v 68 ∨ ¬ v 412 ∨ v 136 ∨ ¬ v 374 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b139 : ¬ v 139 := u2x0 h.g41.c3737 (neg2 b173)
  have b70 : ¬ v 70 := u3x0 h.g7.c631 (neg2 b93) b17
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  exact u4x4 h.g40.c3562 (neg2 b69) (neg2 b137) (neg2 b374) (neg2 b412)

theorem d4710 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 59 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr z))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  exact u3x3 h.g7.c624 (neg2 b69) (neg2 b86) b17

theorem d4715 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 70 ∨ v 67 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4719 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 67 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr z))
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  exact u4x4 (d4715 v h) (neg2 b171) b70 b67 b17

theorem d4724 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 93 ∨ v 577 ∨ v 578 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b577 : ¬ v 577 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b575 : ¬ v 575 := u2x0 h.g34.c3044 (neg2 b79)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d4734 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 182 ∨ v 180 ∨ ¬ v 13 ∨ v 184 ∨ v 181 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : v 183 := u6x4 h.g11.c946 b6 b180 b181 b182 b184
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d4735 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 197 ∨ v 195 ∨ ¬ v 13 ∨ v 199 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 h.g11.c988 b43 b195 b196 b197 b198 b199

theorem d4744 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d4752 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 68 ∨ v 67 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d4765 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 171 ∨ ¬ v 208 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b71 : ¬ v 71 := u2x0 h.g40.c3657 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b67 : ¬ v 67 := u2x0 h.g7.c605 (neg2 b64)
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b136 : ¬ v 136 := u4x0 (d4521 v h) b69 b68 b67
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b172 : ¬ v 172 := u2x1 h.g40.c3607 (neg2 b70)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b173 : v 173 := u5x3 h.g10.c874 b170 b171 b172 b174
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d4767 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 27 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d4783 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 17 ∨ v 497 ∨ v 465 ∨ ¬ v 25 ∨ ¬ v 64 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b464 : ¬ v 464 := u2x0 h.g27.c2371 (neg2 b64)
  have b495 : ¬ v 495 := u2x0 h.g28.c2495 (neg2 b380)
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b466 : ¬ v 466 := u2x0 h.g27.c2377 b54
  have b498 : ¬ v 498 := u2x0 h.g28.c2503 b54
  have b22 : v 22 := u5x0 h.g27.c2378 b463 b464 b465 b466
  have b30 : v 30 := u5x0 h.g28.c2504 b495 b496 b497 b498
  exact u4x4 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d4803 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b139 : v 139 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  have b171 : ¬ v 171 := u2x1 h.g41.c3735 (neg2 b139)
  have b172 : ¬ v 172 := u2x1 h.g41.c3736 (neg2 b139)
  have b173 : ¬ v 173 := u2x1 h.g41.c3737 (neg2 b139)
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4810 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 6 ∨ v 173 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4820 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 305 ∨ v 575 ∨ v 578 ∨ ¬ v 64 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3063 (neg2 b64) b22
  have b577 : ¬ v 577 := u3x0 h.g35.c3071 (neg2 b305) b22
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d4826 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 136 ∨ v 18 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b170 : ¬ v 170 := u2x0 h.g10.c881 (neg2 b64)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c743 (neg2 b64)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d4828 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 208 ∨ ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d4831 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ v 170 ∨ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4838 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 287 ∨ v 171 ∨ v 19 ∨ v 550 ∨ v 578 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  exact u8x8 (d4072 v h) b19 b174 b171 b578 b550 (neg2 b287) (neg2 b79) b170

theorem d4839 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 171 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr z))
  have b174 : ¬ v 174 := u1x0 (d4699 v h) 
  exact u4x4 (d4073 v h) (neg2 b241) b174 b171 b170

theorem d4868 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 373 ∨ v 25 ∨ v 31 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2440 (neg2 b311) b31
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d4869 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 25 ∨ v 31 ∨ ¬ v 94 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b579 : ¬ v 579 := u2x0 h.g35.c3086 (neg2 b80)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b581 : ¬ v 581 := u5x0 (d4868 v h) b373 b25 b31 (neg2 b80)
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d4872 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 609 ∨ v 242 ∨ v 241 ∨ ¬ v 478 ∨ v 240 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b609 : ¬ v 609 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b608 : ¬ v 608 := u2x0 h.g38.c3395 (neg2 b80)
  have b607 : ¬ v 607 := u2x0 h.g38.c3383 (neg2 b80)
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b28 : v 28 := u3x2 h.g38.c3415 (neg2 b610) (neg2 b341)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b32 : v 32 := u3x2 h.g28.c2449 (neg2 b478) (neg2 b365)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  exact u3x3 h.g29.c2575 (neg2 b510) (neg2 b365) b40

theorem d4881 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 1 ∨ ¬ v 69 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b18 : v 18 := u4x3 (d4372 v h) (neg2 b172) (neg2 b59) b135
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  exact u3x3 h.g8.c761 (neg2 b137) (neg2 b84) b2

theorem d4889 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 31 ∨ ¬ v 578 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b23 : v 23 := u3x2 h.g26.c2322 (neg2 b446) (neg2 b359)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d4913 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 212 ∨ ¬ v 23 ∨ v 214 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d4916 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 88 ∨ v 124 ∨ v 371 ∨ ¬ v 59 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 h.g8.c690 (neg2 b88)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b139 : ¬ v 139 := u2x0 h.g41.c3777 (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b172 : ¬ v 172 := u3x2 (d4104 v h) (neg2 b59) b69
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u5x5 (d4767 v h) (neg2 b138) (neg2 b5) (neg2 b91) (neg2 b27) (neg2 b94)

theorem d4926 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 36 ∨ ¬ v 209 ∨ v 177 ∨ v 5 ∨ v 371 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b7 : v 7 := u3x2 h.g12.c1051 (neg2 b209) (neg2 b98)
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d4927 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 26 ∨ v 17 ∨ v 5 ∨ v 371 ∨ ¬ v 101 ∨ ¬ v 193 ∨ ¬ v 173 ∨ ¬ v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b240 : ¬ v 240 := u2x1 h.g41.c3885 (neg2 b173)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b94 : ¬ v 94 := u2x1 h.g9.c817 (neg2 b153)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b209 : v 209 := u4x1 (d4161 v h) (neg2 b173) b208 b205
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b98 : ¬ v 98 := u7x0 (d4926 v h) (neg2 b36) (neg2 b209) b177 b5 b371 (neg2 b39)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x4 h.g10.c932 b5 b175 b176 b177 b179
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b400 : v 400 := u5x2 h.g24.c2126 b11 b399 b401 b402
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b64 : ¬ v 64 := u2x1 h.g24.c2119 (neg2 b400)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b475 : ¬ v 475 := u3x0 h.g27.c2422 (neg2 b380) b30
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4928 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 26 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ v 5 ∨ v 371 ∨ ¬ v 193 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b240 : ¬ v 240 := u2x1 h.g41.c3885 (neg2 b173)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b98 : ¬ v 98 := u7x0 (d4926 v h) (neg2 b36) (neg2 b209) b177 b5 b371 (neg2 b39)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b395 : ¬ v 395 := u2x0 h.g23.c2105 b371
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b30 : v 30 := u9x0 (d4927 v h) b26 b17 b5 b371 (neg2 b101) (neg2 b193) (neg2 b173) (neg2 b31)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b396 : v 396 := u5x2 h.g24.c2115 b9 b395 b397 b398
  have b400 : v 400 := u5x2 h.g24.c2126 b11 b399 b401 b402
  have b63 : ¬ v 63 := u2x1 h.g23.c2108 (neg2 b396)
  have b64 : ¬ v 64 := u2x1 h.g24.c2119 (neg2 b400)
  have b528 : ¬ v 528 := u2x0 h.g30.c2622 b63
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b527 : v 527 := u5x1 h.g30.c2630 b38 b528 b529 b530
  exact u2x2 h.g30.c2621 (neg2 b527) (neg2 b380)

theorem d4929 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 17 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 36 ∨ v 91 ∨ v 371 ∨ ¬ v 193 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b240 : ¬ v 240 := u2x1 h.g41.c3885 (neg2 b173)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b139 : ¬ v 139 := u2x0 h.g41.c3737 (neg2 b173)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d4930 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ v 5 ∨ v 371 ∨ ¬ v 193 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b240 : ¬ v 240 := u2x1 h.g41.c3885 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b139 : ¬ v 139 := u2x0 h.g41.c3737 (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b17 : v 17 := u9x0 (d4928 v h) b26 (neg2 b31) (neg2 b13) (neg2 b209) b5 b371 (neg2 b193) (neg2 b173)
  have b38 : v 38 := u11x0 (d4929 v h) (neg2 b17) b34 (neg2 b2) (neg2 b15) (neg2 b31) (neg2 b36) b91 b371 (neg2 b193) (neg2 b173)
  have b30 : ¬ v 30 := u4x0 h.g5.c446 (neg2 b31) (neg2 b38) (neg2 b39)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4931 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 24 ∨ v 252 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 29 ∨ v 371 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d4932 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 26 ∨ ¬ v 17 ∨ ¬ v 92 ∨ v 2 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 371 ∨ ¬ v 244 ∨ v 253 ∨ ¬ v 39 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b507 : v 507 := u4x0 h.g29.c2535 b508 b509 b510
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b477 : ¬ v 477 := u4x2 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b507)
  have b478 : ¬ v 478 := u4x2 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b507)
  have b476 : ¬ v 476 := u4x2 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b507)
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b3 : ¬ v 3 := u8x0 (d4931 v h) (neg2 b24) b252 (neg2 b25) (neg2 b17) (neg2 b29) b371 b253
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4933 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 373 ∨ v 326 ∨ v 278 ∨ v 280 ∨ v 328 ∨ ¬ v 92 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4934 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 17 ∨ ¬ v 92 ∨ v 2 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 123 ∨ v 118 ∨ v 371 ∨ ¬ v 244 ∨ v 253 ∨ ¬ v 39 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b25 : ¬ v 25 := u14x0 (d4932 v h) b26 (neg2 b17) (neg2 b92) b2 (neg2 b31) (neg2 b13) (neg2 b209) (neg2 b69) b371 (neg2 b244) b253 (neg2 b39) (neg2 b93)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b224 : v 224 := u6x5 h.g12.c1098 b20 b220 b221 b222 b223
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b475 : v 475 := u4x0 h.g27.c2409 b476 b477 b478
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b373 : ¬ v 373 := u3x0 h.g23.c2049 (neg2 b60) b2
  have b3 : v 3 := u8x0 (d4933 v h) b373 b326 b278 b280 b328 (neg2 b92) b371
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u6x6 h.g12.c1084 b8 b215 b216 b217 b218 b219

theorem d4935 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 92 ∨ v 2 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ ¬ v 69 ∨ v 123 ∨ v 118 ∨ v 371 ∨ ¬ v 244 ∨ v 253 ∨ ¬ v 39 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b26 : v 26 := u15x0 (d4934 v h) (neg2 b17) (neg2 b92) b2 (neg2 b31) (neg2 b13) (neg2 b209) (neg2 b69) b123 b118 b371 (neg2 b244) b253 (neg2 b39) (neg2 b93)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : ¬ v 38 := u4x2 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b309 : ¬ v 309 := u3x0 h.g17.c1548 (neg2 b93) b22
  have b357 : ¬ v 357 := u3x0 h.g21.c1920 (neg2 b93) b22
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b305 : ¬ v 305 := u5x0 (d4236 v h) b310 b309 b306 b307
  have b353 : ¬ v 353 := u5x1 (d4239 v h) b358 b357 b354 b355
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : v 539 := u5x1 h.g30.c2661 (neg2 b84) b540 b541 b542
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b479 : ¬ v 479 := u2x0 h.g28.c2450 b378
  exact u5x5 h.g28.c2460 b25 b479 b480 b481 b482

theorem d4936 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 209 ∨ v 5 ∨ v 371 ∨ ¬ v 193 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g41.c3886 (neg2 b173)
  have b240 : ¬ v 240 := u2x1 h.g41.c3885 (neg2 b173)
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b98 : ¬ v 98 := u7x0 (d4926 v h) (neg2 b36) (neg2 b209) b177 b5 b371 (neg2 b39)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b383 : ¬ v 383 := u2x0 h.g23.c2072 b371
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b139 : ¬ v 139 := u2x0 h.g41.c3737 (neg2 b173)
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b2 : ¬ v 2 := u8x0 (d4930 v h) (neg2 b31) (neg2 b13) (neg2 b209) b5 b371 (neg2 b193) (neg2 b173)
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u3x2 h.g9.c769 (neg2 b138) (neg2 b93)
  have b17 : ¬ v 17 := u15x0 (d4935 v h) (neg2 b18) (neg2 b92) b2 (neg2 b31) (neg2 b13) (neg2 b209) (neg2 b69) b123 b118 b371 (neg2 b244) b253 (neg2 b39) (neg2 b93)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b26 : v 26 := u9x1 (d4928 v h) b17 (neg2 b31) (neg2 b13) (neg2 b209) b5 b371 (neg2 b193) (neg2 b173)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b507 : v 507 := u4x0 h.g29.c2535 b508 b509 b510
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b384 : v 384 := u5x2 h.g23.c2082 b2 b383 b385 b386
  exact u2x2 h.g23.c2075 (neg2 b384) (neg2 b60)

theorem d4937 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 21 ∨ ¬ v 12 ∨ v 10 ∨ ¬ v 22 ∨ ¬ v 138 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d4941 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 10 ∨ ¬ v 21 ∨ v 209 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b205 : ¬ v 205 := u2x0 h.g11.c1014 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d4942 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 5 ∨ v 368 ∨ v 320 ∨ v 23 ∨ v 214 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 604 ∨ v 576 ∨ ¬ v 84 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b314 : ¬ v 314 := u3x0 h.g18.c1584 (neg2 b84) b13
  have b362 : ¬ v 362 := u3x0 h.g22.c1956 (neg2 b84) b13
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b7 : v 7 := u6x0 h.g12.c1070 b210 b211 b212 b213 b214
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b575 : v 575 := u5x1 h.g34.c3040 (neg2 b93) b576 b577 b578
  have b603 : v 603 := u5x1 h.g37.c3337 (neg2 b100) b604 b605 b606
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  exact u2x2 h.g37.c3338 (neg2 b603) b382

theorem d4943 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 368 ∨ v 320 ∨ ¬ v 32 ∨ v 33 ∨ v 248 ∨ ¬ v 39 ∨ v 23 ∨ ¬ v 14 ∨ v 303 ∨ v 351 ∨ v 214 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 94 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 10 ∨ ¬ v 244 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b37 : ¬ v 37 := u4x2 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b172 : ¬ v 172 := u3x0 (d4710 v h) (neg2 b59) b17
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b83 : ¬ v 83 := u2x1 h.g22.c2030 b371
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b13 : v 13 := u12x0 (d4942 v h) b5 b368 b320 b23 b214 (neg2 b20) (neg2 b93) b604 b576 (neg2 b84) b371
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b26 : ¬ v 26 := u4x2 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b32)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b507 : v 507 := u4x0 h.g29.c2535 b508 b509 b510
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b36 : ¬ v 36 := u4x2 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b38)
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b423 : ¬ v 423 := u2x0 h.g25.c2220 b376
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  exact u5x5 h.g25.c2230 b8 b423 b424 b425 b426

theorem d4945 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 368 ∨ v 320 ∨ ¬ v 32 ∨ v 33 ∨ v 23 ∨ ¬ v 14 ∨ v 303 ∨ v 351 ∨ v 214 ∨ v 8 ∨ ¬ v 208 ∨ v 17 ∨ ¬ v 137 ∨ ¬ v 10 ∨ ¬ v 244 ∨ v 371 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b79 : ¬ v 79 := u2x1 h.g22.c2026 b371
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b170 : ¬ v 170 := u2x0 h.g10.c876 (neg2 b59)
  have b172 : ¬ v 172 := u3x0 (d4710 v h) (neg2 b59) b17
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b81 : ¬ v 81 := u2x1 h.g22.c2028 b371
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b80 : ¬ v 80 := u2x1 h.g22.c2027 b371
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b13 : v 13 := u12x0 (d4942 v h) b5 b368 b320 b23 b214 (neg2 b20) (neg2 b93) b604 b576 (neg2 b84) b371
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b98 : ¬ v 98 := u3x1 h.g13.c1189 (neg2 b244) b9
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b36 : ¬ v 36 := u4x2 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b38)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b39 : ¬ v 39 := u22x6 (d4943 v h) b5 b368 b320 (neg2 b32) b33 b248 b23 (neg2 b14) b303 b351 b214 b8 (neg2 b20) (neg2 b94) b17 (neg2 b84) (neg2 b2) (neg2 b85) (neg2 b10) (neg2 b244) b371
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b227 : v 227 := u6x3 h.g12.c1112 b36 b225 b226 b228 b229
  have b26 : ¬ v 26 := u4x2 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b32)
  have b87 : v 87 := u2x1 h.g12.c1103 (neg2 b227)
  exact u3x3 h.g8.c763 (neg2 b137) (neg2 b87) b26

theorem d4947 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 242 ∨ v 368 ∨ v 320 ∨ v 241 ∨ v 366 ∨ v 318 ∨ v 240 ∨ v 319 ∨ v 367 ∨ v 612 ∨ v 611 ∨ v 24 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4948 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 242 ∨ v 241 ∨ v 240 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b244 : ¬ v 244 := u3x0 h.g13.c1192 (neg2 b101) b29
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d4949 (v : Nat → Prop) (h : Inputs v) : v 242 ∨ v 368 ∨ v 320 ∨ v 172 ∨ v 207 ∨ v 241 ∨ v 366 ∨ v 318 ∨ v 170 ∨ v 240 ∨ v 206 ∨ v 319 ∨ v 367 ∨ v 612 ∨ v 611 ∨ v 32 ∨ v 29 ∨ v 24 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : ¬ v 242 := fun z => rejected (Or.inl z)
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b93 : ¬ v 93 := u14x0 (d4947 v h) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4950 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 207 ∨ v 170 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b208 : ¬ v 208 := u2x0 h.g42.c3927 (neg2 b242)
  have b209 : ¬ v 209 := u2x0 h.g42.c3936 (neg2 b242)
  have b171 : v 171 := u3x2 (d4235 v h) (neg2 b242) b170
  have b205 : v 205 := u5x0 h.g11.c1012 b206 b207 b208 b209
  exact u2x2 h.g41.c3830 (neg2 b171) (neg2 b205)

theorem d4951 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 207 ∨ v 241 ∨ v 366 ∨ v 318 ∨ v 170 ∨ v 240 ∨ v 206 ∨ v 319 ∨ v 367 ∨ v 612 ∨ v 611 ∨ v 40 ∨ v 32 ∨ v 29 ∨ v 24 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b257 : v 257 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b86 : ¬ v 86 := u2x1 h.g14.c1228 (neg2 b257)
  have b320 : ¬ v 320 := u3x0 h.g18.c1634 (neg2 b88) b40
  have b368 : ¬ v 368 := u3x0 h.g22.c2006 (neg2 b88) b40
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u19x19 (d4949 v h) b242 b368 b320 b172 b207 b241 b366 b318 b170 b240 b206 b319 b367 b612 b611 b32 b29 b24 b21

theorem d4952 (v : Nat → Prop) (h : Inputs v) : v 207 ∨ v 241 ∨ v 256 ∨ v 255 ∨ v 366 ∨ v 318 ∨ v 170 ∨ v 240 ∨ v 206 ∨ v 319 ∨ v 367 ∨ v 612 ∨ v 611 ∨ v 40 ∨ v 36 ∨ v 32 ∨ v 29 ∨ v 24 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : ¬ v 207 := fun z => rejected (Or.inl z)
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b257 : ¬ v 257 := u17x0 (d4951 v h) b207 b241 b366 b318 b170 b240 b206 b319 b367 b612 b611 b40 b32 b29 b24 b21
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b93 : ¬ v 93 := u2x1 h.g14.c1231 (neg2 b258)
  have b208 : ¬ v 208 := u3x0 h.g12.c1047 (neg2 b95) b36
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b205 : v 205 := u5x0 h.g11.c1012 b206 b207 b208 b209
  have b171 : ¬ v 171 := u2x0 h.g41.c3830 (neg2 b205)
  have b172 : ¬ v 172 := u2x0 h.g41.c3837 (neg2 b205)
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d4953 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 40 ∨ v 157 ∨ v 36 ∨ v 34 ∨ v 39 ∨ v 32 ∨ v 27 ∨ v 187 ∨ v 188 ∨ v 29 ∨ v 212 ∨ v 24 ∨ v 21 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u2x1 h.g14.c1239 (neg2 b261)
  have b80 : ¬ v 80 := u2x1 h.g14.c1240 (neg2 b261)
  have b156 : ¬ v 156 := u2x0 h.g9.c826 (neg2 b81)
  have b607 : ¬ v 607 := u2x0 h.g38.c3384 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b155 : v 155 := u6x1 h.g9.c836 b34 b156 b157 b158 b159
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b240 : ¬ v 240 := u3x0 h.g13.c1163 (neg2 b74) b29
  have b170 : ¬ v 170 := u3x0 h.g10.c886 (neg2 b74) b27
  have b318 : ¬ v 318 := u3x0 h.g18.c1618 (neg2 b74) b32
  have b366 : ¬ v 366 := u3x0 h.g22.c1990 (neg2 b74) b32
  have b75 : ¬ v 75 := u2x1 h.g9.c824 (neg2 b155)
  have b186 : v 186 := u6x2 h.g11.c960 b27 b185 b187 b188 b189
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b66 : ¬ v 66 := u2x1 h.g13.c1149 b75
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b79 : v 79 := u2x1 h.g11.c949 (neg2 b186)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b241 : ¬ v 241 := u3x0 h.g13.c1170 (neg2 b79) b21
  have b207 : v 207 := u19x0 (d4952 v h) b241 b256 b255 b366 b318 b170 b240 b206 b319 b367 b612 b611 b40 b36 b32 b29 b24 b21
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b70 : ¬ v 70 := u2x0 h.g40.c3647 (neg2 b207)
  have b71 : ¬ v 71 := u2x0 h.g40.c3656 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b88 : ¬ v 88 := u3x1 h.g12.c1040 (neg2 b207) b36
  have b84 : ¬ v 84 := u3x1 h.g12.c1037 (neg2 b207) b7
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b68 : ¬ v 68 := u2x0 h.g40.c3550 (neg2 b135)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b317 : ¬ v 317 := u5x0 (d4176 v h) (neg2 b81) b39 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b102 : ¬ v 102 := u5x0 h.g38.c3419 b611 b612 b613 b614
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d4954 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 136 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr z))
  have b137 : ¬ v 137 := u2x0 h.g41.c3717 (neg2 b170)
  have b138 : ¬ v 138 := u2x0 h.g41.c3725 (neg2 b170)
  have b139 : ¬ v 139 := u2x0 h.g41.c3734 (neg2 b170)
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d4956 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr z)
  have b136 : ¬ v 136 := u2x0 h.g40.c3710 (neg2 b170)
  exact u3x3 (d4954 v h) (neg2 b170) b136 b135

theorem d4957 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 170 ∨ v 171 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d4958 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 157 ∨ v 36 ∨ v 34 ∨ v 39 ∨ v 32 ∨ v 27 ∨ v 262 ∨ v 187 ∨ v 263 ∨ v 188 ∨ v 29 ∨ v 212 ∨ v 24 ∨ v 21 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b261 : ¬ v 261 := u16x0 (d4953 v h) b40 b157 b36 b34 b39 b32 b27 b187 b188 b29 b212 b24 b21 b6 b7
  have b260 : v 260 := u6x1 h.g14.c1250 b29 b261 b262 b263 b264
  have b75 : v 75 := u2x1 h.g14.c1237 (neg2 b260)
  have b74 : ¬ v 74 := u2x1 h.g14.c1238 (neg2 b260)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b318 : ¬ v 318 := u3x0 h.g18.c1619 (neg2 b75) b40
  have b366 : ¬ v 366 := u3x0 h.g22.c1991 (neg2 b75) b40
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b66 : ¬ v 66 := u2x1 h.g11.c1011 b74
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b186 : ¬ v 186 := u2x0 h.g11.c950 (neg2 b80)
  have b611 : ¬ v 611 := u2x0 h.g38.c3424 (neg2 b80)
  have b241 : ¬ v 241 := u3x0 h.g13.c1171 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b81 : ¬ v 81 := u2x1 h.g9.c826 (neg2 b156)
  have b185 : v 185 := u6x1 h.g11.c960 b27 b186 b187 b188 b189
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b73 : v 73 := u2x1 h.g11.c947 (neg2 b185)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b240 : ¬ v 240 := u3x0 h.g13.c1162 (neg2 b73) b21
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b206 : v 206 := u19x8 (d4952 v h) b207 b241 b256 b255 b366 b318 b170 b240 b319 b367 b612 b611 b40 b36 b32 b29 b24 b21
  have b172 : ¬ v 172 := u2x0 h.g41.c3838 (neg2 b206)
  have b173 : ¬ v 173 := u2x0 h.g41.c3846 (neg2 b206)
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d4959 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 209 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr z))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d4960 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 207 ∨ v 241 ∨ v 240 ∨ v 206 ∨ v 171 ∨ v 136 ∨ v 36 ∨ v 34 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 20 ∨ v 21 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b256 : v 256 := u6x2 h.g14.c1236 b21 b255 b257 b258 b259
  have b79 : v 79 := u2x1 h.g10.c865 b73
  exact u2x2 h.g14.c1226 (neg2 b256) (neg2 b79)

theorem d4961 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b73 : v 73 := u2x1 h.g10.c875 (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  exact u3x3 h.g8.c747 (neg2 b135) (neg2 b73) b18

theorem d4962 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 40 ∨ v 32 ∨ v 27 ∨ ¬ v 26 ∨ v 36 ∨ v 29 ∨ ¬ v 25 ∨ v 212 ∨ v 24 ∨ ¬ v 23 ∨ ¬ v 22 ∨ v 21 ∨ ¬ v 17 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b31 : ¬ v 31 := u4x3 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b157 : v 157 := u17x1 (d4958 v h) b40 b36 b34 b39 b32 b27 b262 b187 b263 b188 b29 b212 b24 b21 b6 b7
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d4963 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 33 ∨ v 40 ∨ v 32 ∨ v 207 ∨ v 36 ∨ ¬ v 81 ∨ v 241 ∨ v 240 ∨ v 29 ∨ v 170 ∨ v 24 ∨ v 21 ∨ v 16 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  exact u19x19 (d4952 v h) b207 b241 b256 b255 b366 b318 b170 b240 b206 b319 b367 b612 b611 b40 b36 b32 b29 b24 b21

theorem d4964 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 171 ∨ v 207 ∨ v 36 ∨ ¬ v 81 ∨ v 241 ∨ v 240 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 20 ∨ v 21 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  exact u15x15 (d4960 v h) b170 b207 b241 b240 b206 b171 b136 b36 b34 b29 b259 b18 b20 b21 b6

theorem d4965 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 32 ∨ ¬ v 26 ∨ v 207 ∨ v 36 ∨ ¬ v 81 ∨ v 241 ∨ v 240 ∨ v 29 ∨ ¬ v 25 ∨ v 24 ∨ ¬ v 23 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b226 : ¬ v 226 := u2x0 h.g12.c1102 (neg2 b81)
  have b11 : ¬ v 11 := u4x0 h.g0.c54 (neg2 b13) (neg2 b22) (neg2 b23)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b229 : ¬ v 229 := u2x0 h.g12.c1111 b40
  have b33 : ¬ v 33 := u16x0 (d4962 v h) b40 b32 b27 (neg2 b26) b36 b29 (neg2 b25) b212 b24 (neg2 b23) (neg2 b22) b21 (neg2 b17) b6 b7
  have b171 : ¬ v 171 := u15x0 (d4963 v h) b33 b40 b32 b207 b36 (neg2 b81) b241 b240 b29 b170 b24 b21 b16 b6
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b34 : v 34 := u13x0 (d4964 v h) b171 b207 b36 (neg2 b81) b241 b240 b29 b259 b18 b20 b21 b6
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b287 : ¬ v 287 := u7x0 (d4284 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x0 (d4285 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b225 : v 225 := u6x1 h.g12.c1112 b36 b226 b227 b228 b229
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b75 : ¬ v 75 := u2x1 h.g12.c1100 (neg2 b225)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d4966 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 207 ∨ v 36 ∨ ¬ v 81 ∨ v 241 ∨ v 240 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 20 ∨ v 21 ∨ ¬ v 15 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b171 : ¬ v 171 := u3x0 h.g10.c895 (neg2 b81) b35
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  exact u15x15 (d4960 v h) b170 b207 b241 b240 b206 b171 b136 b36 b34 b29 b259 b18 b20 b21 b6

theorem d4967 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 207 ∨ v 36 ∨ ¬ v 81 ∨ v 241 ∨ v 240 ∨ v 29 ∨ ¬ v 25 ∨ ¬ v 23 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b40 : ¬ v 40 := u15x0 (d4966 v h) b207 b36 (neg2 b81) b241 b240 b29 b259 b18 b20 b21 (neg2 b15) b6 (neg2 b5) (neg2 b2)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  exact u22x22 (d4965 v h) b40 b32 (neg2 b26) b207 b36 (neg2 b81) b241 b240 b29 (neg2 b25) b24 (neg2 b23) (neg2 b22) b20 b21 (neg2 b17) b16 (neg2 b13) b6 b7 (neg2 b5) (neg2 b2)

theorem d4970 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 182 ∨ v 184 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  exact u8x8 (d4734 v h) (neg2 b10) b182 b180 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)

theorem d4971 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 241 ∨ v 240 ∨ v 36 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 25 ∨ ¬ v 23 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b607 : ¬ v 607 := u2x0 h.g38.c3384 (neg2 b81)
  have b121 : ¬ v 121 := u2x0 h.g8.c688 (neg2 b81)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b11 : ¬ v 11 := u4x0 h.g0.c54 (neg2 b13) (neg2 b22) (neg2 b23)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b207 : v 207 := u20x1 (d4967 v h) (neg2 b26) b36 (neg2 b81) b241 b240 b29 (neg2 b25) (neg2 b23) (neg2 b22) b20 b21 (neg2 b17) b16 (neg2 b15) (neg2 b13) b6 b7 (neg2 b5) (neg2 b2)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b88 : ¬ v 88 := u3x1 h.g12.c1040 (neg2 b207) b36
  have b84 : ¬ v 84 := u3x1 h.g12.c1037 (neg2 b207) b7
  have b171 : v 171 := u4x2 (d4957 v h) (neg2 b207) b170 b27
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b33 : ¬ v 33 := u16x0 (d4962 v h) b40 b32 b27 (neg2 b26) b36 b29 (neg2 b25) b212 b24 (neg2 b23) (neg2 b22) b21 (neg2 b17) b6 b7
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b120 : v 120 := u6x1 h.g8.c698 b33 b121 b122 b123 b124
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b57 : v 57 := u2x1 h.g8.c685 (neg2 b120)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b317 : ¬ v 317 := u5x0 (d4176 v h) (neg2 b81) b39 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b101 : ¬ v 101 := u5x0 h.g38.c3378 b607 b608 b609 b610
  have b102 : ¬ v 102 := u5x0 h.g38.c3419 b611 b612 b613 b614
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d4972 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ v 207 ∨ v 40 ∨ v 241 ∨ v 240 ∨ v 36 ∨ ¬ v 81 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b34 : v 34 := u13x0 (d4964 v h) b171 b207 b36 (neg2 b81) b241 b240 b29 b259 b18 b20 b21 b6
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b287 : ¬ v 287 := u7x0 (d4284 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x0 (d4285 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4973 (v : Nat → Prop) (h : Inputs v) : v 207 ∨ v 40 ∨ v 26 ∨ v 241 ∨ v 240 ∨ v 36 ∨ ¬ v 81 ∨ v 29 ∨ v 24 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 15 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : ¬ v 207 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b171 : v 171 := u16x0 (d4972 v h) b207 b40 b241 b240 b36 (neg2 b81) b29 b259 b18 b444 b20 b21 b6 (neg2 b5) (neg2 b2)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b32 : v 32 := u19x15 (d4952 v h) b207 b241 b256 b255 b366 b318 b170 b240 b206 b319 b367 b612 b611 b40 b36 b29 b24 b21
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  exact u4x4 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27) (neg2 b32)

theorem d4974 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 26 ∨ ¬ v 81 ∨ v 262 ∨ v 263 ∨ v 29 ∨ v 18 ∨ v 20 ∨ ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b86 : ¬ v 86 := u3x1 h.g12.c1039 (neg2 b207) b20
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b260 : ¬ v 260 := u2x0 h.g14.c1237 b75
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b261 : ¬ v 261 := u2x0 h.g14.c1240 (neg2 b80)
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  exact u2x2 h.g14.c1249 (neg2 b264) b32

theorem d4975 (v : Nat → Prop) (h : Inputs v) : v 241 ∨ v 240 ∨ v 36 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 25 ∨ ¬ v 23 ∨ v 444 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : ¬ v 241 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b31 : ¬ v 31 := u4x3 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b26 : ¬ v 26 := u19x0 (d4971 v h) b241 b240 b36 (neg2 b81) b29 (neg2 b25) (neg2 b23) (neg2 b22) b20 b21 (neg2 b17) b16 (neg2 b15) (neg2 b13) b6 b7 (neg2 b5) (neg2 b2)
  have b207 : ¬ v 207 := u11x0 (d4974 v h) b26 (neg2 b81) b262 b263 b29 b18 b20 (neg2 b15) (neg2 b5) (neg2 b2)
  have b40 : ¬ v 40 := u15x0 (d4966 v h) b207 b36 (neg2 b81) b241 b240 b29 b259 b18 b20 b21 (neg2 b15) b6 (neg2 b5) (neg2 b2)
  exact u18x18 (d4973 v h) b207 b40 b26 b241 b240 b36 (neg2 b81) b29 b24 b18 b444 b20 b21 b16 (neg2 b15) b6 (neg2 b5) (neg2 b2)

theorem d4976 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 170 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr z))
  have b79 : ¬ v 79 := u3x1 h.g13.c1170 (neg2 b241) b21
  have b171 : v 171 := u3x1 (d4839 v h) (neg2 b241) b170
  exact u2x2 h.g10.c890 (neg2 b171) b79

theorem d4977 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr z)
  have b171 : ¬ v 171 := u2x0 h.g41.c3870 (neg2 b240)
  have b172 : ¬ v 172 := u2x0 h.g41.c3877 (neg2 b240)
  have b173 : ¬ v 173 := u2x0 h.g41.c3885 (neg2 b240)
  exact u4x4 (d4831 v h) b172 b173 b170 b171

theorem d4978 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 32 ∨ v 27 ∨ v 207 ∨ v 40 ∨ v 33 ∨ ¬ v 81 ∨ v 29 ∨ v 170 ∨ v 24 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b579 : ¬ v 579 := u2x0 h.g35.c3087 (neg2 b81)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b61 : ¬ v 61 := u2x1 h.g10.c891 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b257 : ¬ v 257 := u17x0 (d4951 v h) b207 b241 b366 b318 b170 b240 b206 b319 b367 b612 b611 b40 b32 b29 b24 b21
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b317 : ¬ v 317 := u5x0 (d4176 v h) (neg2 b81) b39 (neg2 b95) b40
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b473 : v 473 := u5x3 h.g27.c2400 b24 b471 b472 b474
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b287 : v 287 := u2x1 h.g27.c2394 (neg2 b473)
  exact u3x3 h.g35.c3109 (neg2 b581) (neg2 b287) b27

theorem d4979 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 102 ∨ v 321 ∨ v 369 ∨ v 368 ∨ v 320 ∨ v 40 ∨ ¬ v 81 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4980 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 207 ∨ v 40 ∨ v 33 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 23 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b171 : ¬ v 171 := u16x0 (d4978 v h) b32 b27 b207 b40 b33 (neg2 b81) b29 b170 b24 b20 b21 b16 (neg2 b13) b6 (neg2 b5)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b72 : ¬ v 72 := u9x0 (d4979 v h) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16
  have b135 : ¬ v 135 := u2x0 h.g8.c737 b72
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b287 : ¬ v 287 := u7x0 (d4284 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x0 (d4285 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4981 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 264 ∨ v 26 ∨ v 68 ∨ v 33 ∨ v 262 ∨ v 263 ∨ v 29 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b75 : ¬ v 75 := u3x1 h.g7.c611 (neg2 b67) b33
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b260 : ¬ v 260 := u2x0 h.g14.c1237 b75
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b261 : v 261 := u6x2 h.g14.c1250 b29 b260 b262 b263 b264
  exact u2x2 h.g14.c1240 (neg2 b261) (neg2 b80)

theorem d4982 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 26 ∨ v 207 ∨ v 40 ∨ v 33 ∨ ¬ v 81 ∨ v 262 ∨ v 263 ∨ v 29 ∨ v 241 ∨ v 24 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 16 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b171 : ¬ v 171 := u9x0 (d4981 v h) b264 b26 b68 b33 b262 b263 b29 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b72 : ¬ v 72 := u9x0 (d4979 v h) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16
  have b135 : ¬ v 135 := u2x0 h.g8.c737 b72
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b287 : ¬ v 287 := u7x0 (d4284 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x0 (d4285 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4983 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 27 ∨ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c748 (neg2 b135) (neg2 b74) b26

theorem d4984 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 189 ∨ v 27 ∨ v 26 ∨ v 187 ∨ v 188 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b185 : ¬ v 185 := u2x0 h.g11.c947 b73
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b186 : v 186 := u6x2 h.g11.c960 b27 b185 b187 b188 b189
  exact u2x2 h.g11.c950 (neg2 b186) (neg2 b80)

theorem d4985 (v : Nat → Prop) (h : Inputs v) : v 207 ∨ v 40 ∨ v 33 ∨ ¬ v 81 ∨ v 262 ∨ v 187 ∨ v 263 ∨ v 188 ∨ v 29 ∨ ¬ v 23 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : ¬ v 207 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b26 : ¬ v 26 := u16x0 (d4980 v h) b207 b40 b33 (neg2 b81) b29 (neg2 b23) b444 b20 b21 b16 (neg2 b15) (neg2 b13) b6 (neg2 b5) (neg2 b2)
  have b32 : v 32 := u18x0 (d4982 v h) b26 b207 b40 b33 (neg2 b81) b262 b263 b29 b241 b24 b18 b444 b20 b16 b6 (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b32)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b135 : ¬ v 135 := u7x0 (d4984 v h) b189 b27 b26 b187 b188 b18
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : v 185 := u6x1 h.g11.c960 b27 b186 b187 b188 b189
  exact u2x2 h.g11.c948 (neg2 b185) (neg2 b74)

theorem d4986 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 313 ∨ v 361 ∨ v 360 ∨ v 312 ∨ v 211 ∨ v 39 ∨ v 580 ∨ v 210 ∨ v 314 ∨ v 362 ∨ v 579 ∨ v 29 ∨ v 212 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b581 : ¬ v 581 := u2x0 h.g35.c3106 b311
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d4987 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 33 ∨ ¬ v 81 ∨ v 262 ∨ v 187 ∨ v 31 ∨ v 29 ∨ v 212 ∨ ¬ v 23 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 15 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b607 : ¬ v 607 := u2x0 h.g38.c3384 (neg2 b81)
  have b579 : ¬ v 579 := u2x0 h.g35.c3087 (neg2 b81)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b207 : v 207 := u19x0 (d4985 v h) b40 b33 (neg2 b81) b262 b187 b263 b188 b29 (neg2 b23) b444 b20 b21 b16 (neg2 b15) (neg2 b13) b6 (neg2 b5) (neg2 b2)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b70 : ¬ v 70 := u2x0 h.g40.c3647 (neg2 b207)
  have b71 : ¬ v 71 := u2x0 h.g40.c3656 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b84 : ¬ v 84 := u3x1 h.g12.c1037 (neg2 b207) b7
  have b86 : ¬ v 86 := u3x1 h.g12.c1039 (neg2 b207) b20
  have b26 : v 26 := u11x1 (d4974 v h) (neg2 b207) (neg2 b81) b262 b263 b29 b18 b20 (neg2 b15) (neg2 b5) (neg2 b2)
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b362 : ¬ v 362 := u3x0 h.g22.c1959 (neg2 b87) b31
  have b314 : ¬ v 314 := u3x0 h.g18.c1587 (neg2 b87) b31
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b244 : ¬ v 244 := u15x0 (d4986 v h) b313 b361 b360 b312 b211 b39 b580 b210 b314 b362 b579 b29 b212 b7
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b317 : ¬ v 317 := u5x0 (d4176 v h) (neg2 b81) b39 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b609 : ¬ v 609 := u2x0 h.g38.c3403 b317
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d4988 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ ¬ v 25 ∨ ¬ v 23 ∨ v 444 ∨ ¬ v 22 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b31 : ¬ v 31 := u4x3 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b11 : ¬ v 11 := u4x0 h.g0.c54 (neg2 b13) (neg2 b22) (neg2 b23)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b36 : v 36 := u19x2 (d4975 v h) b241 b240 (neg2 b81) b29 (neg2 b25) (neg2 b23) b444 (neg2 b22) b20 b21 (neg2 b17) b16 (neg2 b15) (neg2 b13) b6 b7 (neg2 b5) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b40 : v 40 := u20x0 (d4987 v h) b33 (neg2 b81) b262 b187 b31 b29 b212 (neg2 b23) b444 b20 b21 b16 (neg2 b15) b14 (neg2 b13) b6 b7 (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b171 : ¬ v 171 := u3x0 h.g10.c895 (neg2 b81) b35
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b332 : ¬ v 332 := u3x0 h.g19.c1732 (neg2 b86) b18
  have b284 : ¬ v 284 := u3x0 h.g15.c1360 (neg2 b86) b18
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d4989 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 35 ∨ v 40 ∨ v 612 ∨ v 508 ∨ v 443 ∨ ¬ v 377 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b287 : ¬ v 287 := u7x0 (d4284 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x0 (d4285 v h) (neg2 b377) b40 b612 b508 (neg2 b102) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4990 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 75 ∨ v 29 ∨ ¬ v 25 ∨ v 241 ∨ v 24 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 16 ∨ ¬ v 15 ∨ v 6 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b70 : ¬ v 70 := u2x0 h.g40.c3647 (neg2 b207)
  have b71 : ¬ v 71 := u2x0 h.g40.c3656 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b84 : ¬ v 84 := u3x1 h.g12.c1037 (neg2 b207) b7
  have b86 : ¬ v 86 := u3x1 h.g12.c1039 (neg2 b207) b20
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b344 : ¬ v 344 := u3x0 h.g20.c1823 (neg2 b87) b28
  have b296 : ¬ v 296 := u3x0 h.g16.c1451 (neg2 b87) b28
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b343 : ¬ v 343 := u3x0 h.g20.c1815 (neg2 b79) b20
  have b295 : ¬ v 295 := u3x0 h.g16.c1443 (neg2 b79) b20
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b68 : ¬ v 68 := u2x0 h.g40.c3550 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b27 : v 27 := u4x1 (d4983 v h) (neg2 b171) b26 b18
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1633 (neg2 b87) b32
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b345 : ¬ v 345 := u3x0 h.g20.c1831 (neg2 b95) b36
  have b297 : ¬ v 297 := u3x0 h.g16.c1459 (neg2 b95) b36
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4991 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 40 ∨ v 207 ∨ ¬ v 75 ∨ v 29 ∨ v 241 ∨ v 18 ∨ v 444 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b205 : ¬ v 205 := u2x1 h.g41.c3830 (neg2 b171)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b242 : ¬ v 242 := u4x0 (d4950 v h) b207 b170 b206
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d4992 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 171 ∨ v 40 ∨ v 207 ∨ v 256 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b255 : v 255 := u6x1 h.g14.c1236 b21 b256 b257 b258 b259
  have b73 : ¬ v 73 := u2x1 h.g14.c1224 (neg2 b255)
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  have b66 : ¬ v 66 := u2x1 h.g10.c873 b73
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b34 : v 34 := u15x8 (d4960 v h) b170 b207 b241 b240 b206 b171 b136 b36 b29 b259 b18 b20 b21 b6
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d4993 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 26 ∨ ¬ v 102 ∨ v 138 ∨ v 137 ∨ v 40 ∨ ¬ v 75 ∨ v 139 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b63 : ¬ v 63 := u2x1 h.g11.c1008 b74
  have b66 : ¬ v 66 := u2x1 h.g11.c1011 b74
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  have b136 : ¬ v 136 := u3x0 h.g8.c756 (neg2 b80) b26
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d4994 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 189 ∨ ¬ v 102 ∨ v 138 ∨ v 137 ∨ v 40 ∨ v 261 ∨ ¬ v 75 ∨ v 262 ∨ v 187 ∨ v 263 ∨ v 188 ∨ v 29 ∨ v 18 ∨ v 444 ∨ ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b74 : v 74 := u11x0 (d4993 v h) b26 (neg2 b102) b138 b137 b40 (neg2 b75) b139 b444 (neg2 b5) (neg2 b2)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b27 : ¬ v 27 := u4x2 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b32)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  exact u6x6 h.g11.c960 b27 b185 b186 b187 b188 b189

theorem d4995 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 207 ∨ v 261 ∨ v 256 ∨ ¬ v 75 ∨ v 262 ∨ v 187 ∨ v 263 ∨ v 188 ∨ v 29 ∨ v 259 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ ¬ v 15 ∨ v 6 ∨ ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b171 : ¬ v 171 := u11x0 (d4991 v h) b40 b207 (neg2 b75) b29 b241 b18 b444 b20 (neg2 b5) (neg2 b2)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b350 : ¬ v 350 := u3x0 h.g21.c1867 (neg2 b86) b21
  have b302 : ¬ v 302 := u3x0 h.g17.c1495 (neg2 b86) b21
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b36 : v 36 := u14x0 (d4992 v h) b171 b40 b207 b256 b29 b259 b18 b444 b20 b21 b6 (neg2 b5) (neg2 b2)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b300 : ¬ v 300 := u3x0 h.g17.c1482 (neg2 b75) b37
  have b348 : ¬ v 348 := u3x0 h.g21.c1854 (neg2 b75) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b26 : v 26 := u18x0 (d4994 v h) b189 (neg2 b102) b138 b137 b40 b261 (neg2 b75) b262 b187 b263 b188 b29 b18 b444 (neg2 b15) (neg2 b5) (neg2 b2)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b260 : v 260 := u6x1 h.g14.c1250 b29 b261 b262 b263 b264
  have b74 : ¬ v 74 := u2x1 h.g14.c1238 (neg2 b260)
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b63 : ¬ v 63 := u2x1 h.g11.c1008 b74
  have b507 : ¬ v 507 := u2x0 h.g29.c2540 (neg2 b80)
  have b349 : ¬ v 349 := u3x0 h.g21.c1861 (neg2 b80) b29
  have b301 : ¬ v 301 := u3x0 h.g17.c1489 (neg2 b80) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d4996 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 135 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d4997 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 23 ∨ v 444 ∨ ¬ v 22 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g3.c313 (neg2 b17) (neg2 b22) (neg2 b25)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b81 : ¬ v 81 := u19x0 (d4988 v h) b29 (neg2 b25) (neg2 b23) b444 (neg2 b22) b21 (neg2 b17) b16 (neg2 b15) b14 (neg2 b13) b4 b6 b7 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b207 : ¬ v 207 := u17x0 (d4990 v h) (neg2 b75) b29 (neg2 b25) b241 b24 b18 b444 b20 b16 (neg2 b15) b6 b7 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b40 : v 40 := u21x0 (d4995 v h) b207 b261 b256 (neg2 b75) b262 b187 b263 b188 b29 b259 b18 b444 b20 b21 (neg2 b15) b6 (neg2 b10) (neg2 b8) (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  have b290 : ¬ v 290 := u3x0 h.g16.c1405 (neg2 b86) b19
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4998 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 29 ∨ v 40 ∨ ¬ v 75 ∨ v 25 ∨ v 24 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ ¬ v 15 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b366 : ¬ v 366 := u3x0 h.g22.c1991 (neg2 b75) b40
  have b318 : ¬ v 318 := u3x0 h.g18.c1619 (neg2 b75) b40
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b69 : ¬ v 69 := u2x0 h.g40.c3598 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b207 : v 207 := u11x2 (d4991 v h) (neg2 b171) b40 (neg2 b75) b29 b241 b18 b444 b20 (neg2 b5) (neg2 b2)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b68 : ¬ v 68 := u2x0 h.g40.c3550 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b350 : ¬ v 350 := u3x0 h.g21.c1868 (neg2 b87) b29
  have b302 : ¬ v 302 := u3x0 h.g17.c1496 (neg2 b87) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b300 : ¬ v 300 := u3x0 h.g17.c1482 (neg2 b75) b37
  have b348 : ¬ v 348 := u3x0 h.g21.c1854 (neg2 b75) b37
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1633 (neg2 b87) b32
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d4999 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 67 ∨ v 71 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b68 : ¬ v 68 := u2x0 h.g40.c3550 (neg2 b135)
  have b69 : ¬ v 69 := u2x0 h.g40.c3557 (neg2 b135)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d5000 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 40 ∨ v 81 ∨ v 25 ∨ v 24 ∨ v 18 ∨ v 182 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b366 : ¬ v 366 := u3x0 h.g22.c1991 (neg2 b75) b40
  have b318 : ¬ v 318 := u3x0 h.g18.c1619 (neg2 b75) b40
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u14x0 (d4998 v h) b29 b40 (neg2 b75) b25 b24 b18 b444 b20 b21 (neg2 b15) (neg2 b9) (neg2 b5) (neg2 b2)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b320 : ¬ v 320 := u3x0 h.g18.c1632 (neg2 b86) b24
  have b368 : ¬ v 368 := u3x0 h.g22.c2004 (neg2 b86) b24
  have b36 : v 36 := u14x0 (d4992 v h) b171 b40 b207 b256 b29 b259 b18 b444 b20 b21 b6 (neg2 b5) (neg2 b2)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b67 : ¬ v 67 := u3x0 h.g7.c611 (neg2 b75) b33
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b135 : ¬ v 135 := u4x0 (d4999 v h) b67 b71 b70
  have b59 : ¬ v 59 := u4x1 (d4372 v h) (neg2 b172) b135 b18
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d5001 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 189 ∨ v 31 ∨ v 26 ∨ v 27 ∨ v 25 ∨ v 224 ∨ v 18 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b187 : v 187 := u7x4 (d4984 v h) (neg2 b135) b189 b27 b26 b188 b18
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b220 : ¬ v 220 := u2x0 h.g12.c1085 b74
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : ¬ v 94 := u5x3 (d4869 v h) b373 b25 b31 (neg2 b80)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  exact u2x2 h.g12.c1092 (neg2 b223) b94

theorem d5002 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 136 ∨ v 135 ∨ v 171 ∨ v 170 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  exact u2x2 h.g41.c3727 (neg2 b138) (neg2 b172)

theorem d5003 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 135 ∨ v 171 ∨ v 26 ∨ v 366 ∨ v 318 ∨ v 24 ∨ v 18 ∨ v 20 ∨ v 21 ∨ v 16 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b611 : ¬ v 611 := u2x0 h.g38.c3423 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b612 : v 612 := u14x10 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b611 b24 b21
  have b220 : v 220 := u6x1 h.g12.c1098 b20 b221 b222 b223 b224
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b73 : ¬ v 73 := u2x1 h.g12.c1086 (neg2 b220)
  exact u2x2 h.g10.c873 b73 (neg2 b66)

theorem d5004 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 612 ∨ v 508 ∨ v 443 ∨ ¬ v 377 ∨ v 255 ∨ v 135 ∨ v 171 ∨ v 40 ∨ v 256 ∨ v 259 ∨ v 18 ∨ v 444 ∨ v 21 ∨ v 6 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b257 : v 257 := u6x3 h.g14.c1236 b21 b255 b256 b258 b259
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d5005 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 81 ∨ v 25 ∨ v 19 ∨ v 24 ∨ v 18 ∨ v 182 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b318 : ¬ v 318 := u3x0 h.g18.c1619 (neg2 b75) b40
  have b366 : ¬ v 366 := u3x0 h.g22.c1991 (neg2 b75) b40
  have b29 : v 29 := u16x0 (d5000 v h) b40 b81 b25 b24 b18 b182 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b135 : ¬ v 135 := u9x0 (d5001 v h) b189 b31 b26 b27 b25 b224 b18 b20
  have b79 : ¬ v 79 := u12x0 (d5003 v h) b135 b171 b26 b366 b318 b24 b18 b20 b21 b16 b6
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b61 : ¬ v 61 := u2x1 h.g8.c730 b72
  have b63 : ¬ v 63 := u2x1 h.g8.c732 b72
  have b64 : ¬ v 64 := u2x1 h.g8.c733 b72
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b136 : v 136 := u18x0 (d5004 v h) b612 b508 b443 (neg2 b377) b255 b135 b171 b40 b256 b259 b18 b444 b21 b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b68 : v 68 := u4x2 (d4521 v h) (neg2 b136) b69 b67
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b299 : ¬ v 299 := u7x0 (d4151 v h) b548 b19 b21 b460 (neg2 b58) (neg2 b86)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u3x3 h.g32.c2771 (neg2 b549) (neg2 b287) b19

theorem d5006 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 135 ∨ v 336 ∨ v 288 ∨ v 35 ∨ v 256 ∨ v 259 ∨ v 19 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  have b290 : ¬ v 290 := u3x0 h.g16.c1405 (neg2 b86) b19
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b258 : v 258 := u6x4 h.g14.c1236 b21 b255 b256 b257 b259
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5007 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 27 ∨ v 135 ∨ v 336 ∨ v 288 ∨ v 19 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b136 : ¬ v 136 := u3x0 h.g8.c755 (neg2 b79) b18
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b338 : ¬ v 338 := u3x0 h.g20.c1776 (neg2 b85) b6
  have b290 : ¬ v 290 := u3x0 h.g16.c1404 (neg2 b85) b6
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5008 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 255 ∨ v 135 ∨ v 34 ∨ v 256 ∨ v 259 ∨ v 18 ∨ v 21 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b257 : v 257 := u6x3 h.g14.c1236 b21 b255 b256 b258 b259
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  exact u3x3 h.g8.c764 (neg2 b137) (neg2 b88) b34

theorem d5009 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 25 ∨ v 19 ∨ v 24 ∨ v 18 ∨ v 182 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b40 : v 40 := u16x0 (d5005 v h) b81 b25 b19 b24 b18 b182 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b29 : v 29 := u13x0 (d5006 v h) b135 b336 b288 b35 b256 b259 b19 b18 b444 b20 b21 b6
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b79 : ¬ v 79 := u10x0 (d5007 v h) b27 b135 b336 b288 b19 b18 b444 b20 b6
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b61 : ¬ v 61 := u2x1 h.g8.c730 b72
  have b63 : ¬ v 63 := u2x1 h.g8.c732 b72
  have b64 : ¬ v 64 := u2x1 h.g8.c733 b72
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b136 : v 136 := u9x0 (d5008 v h) b255 b135 b34 b256 b259 b18 b21 b6
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b68 : v 68 := u4x2 (d4521 v h) (neg2 b136) b69 b67
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b299 : ¬ v 299 := u7x0 (d4151 v h) b548 b19 b21 b460 (neg2 b58) (neg2 b86)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b534 : v 534 := u5x4 h.g30.c2641 b39 b531 b532 b533
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b55 : v 55 := u2x1 h.g30.c2640 (neg2 b534)
  exact u4x4 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50) (neg2 b55)

theorem d5010 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 40 ∨ v 29 ∨ v 25 ∨ v 24 ∨ v 18 ∨ v 444 ∨ v 20 ∨ v 21 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b75 : ¬ v 75 := u14x3 (d4998 v h) (neg2 b171) b29 b40 b25 b24 b18 b444 b20 b21 (neg2 b15) (neg2 b9) (neg2 b5) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b260 : ¬ v 260 := u2x0 h.g14.c1237 b75
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b220 : ¬ v 220 := u2x0 h.g12.c1085 b74
  have b261 : ¬ v 261 := u2x0 h.g14.c1240 (neg2 b80)
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b94 : ¬ v 94 := u5x3 (d4869 v h) b373 b25 b31 (neg2 b80)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b262 : v 262 := u6x3 h.g14.c1250 b29 b260 b261 b263 b264
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b87 : ¬ v 87 := u2x1 h.g14.c1242 (neg2 b262)
  exact u2x2 h.g12.c1089 (neg2 b222) b87

theorem d5011 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 29 ∨ ¬ v 81 ∨ v 25 ∨ ¬ v 23 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u14x0 (d5010 v h) b40 b29 b25 b24 b18 b444 b20 b21 (neg2 b15) (neg2 b13) (neg2 b9) (neg2 b5) (neg2 b2)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b332 : ¬ v 332 := u3x0 h.g19.c1732 (neg2 b86) b18
  have b284 : ¬ v 284 := u3x0 h.g15.c1360 (neg2 b86) b18
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b36 : v 36 := u16x5 (d4972 v h) b171 b207 b40 b241 b240 (neg2 b81) b29 b259 b18 b444 b20 b21 b6 (neg2 b5) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b26 : ¬ v 26 := u16x0 (d4980 v h) b207 b40 b33 (neg2 b81) b29 (neg2 b23) b444 b20 b21 b16 (neg2 b15) (neg2 b13) b6 (neg2 b5) (neg2 b2)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b135 : v 135 := u6x2 (d5002 v h) b173 b136 b171 b170 b6
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d5012 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 81 ∨ v 25 ∨ ¬ v 23 ∨ v 444 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b40 : v 40 := u15x0 (d5011 v h) b29 (neg2 b81) b25 (neg2 b23) b444 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b171 : ¬ v 171 := u3x0 h.g10.c895 (neg2 b81) b35
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b135 : v 135 := u6x2 (d5002 v h) b173 b136 b171 b170 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b260 : ¬ v 260 := u2x0 h.g14.c1237 b75
  have b74 : ¬ v 74 := u3x1 h.g7.c610 (neg2 b67) b25
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b261 : ¬ v 261 := u2x0 h.g14.c1240 (neg2 b80)
  have b31 : v 31 := u5x2 (d4869 v h) b373 b25 (neg2 b94) (neg2 b80)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b32 : ¬ v 32 := u4x3 h.g1.c84 (neg2 b13) (neg2 b15) (neg2 b31)
  exact u2x2 h.g14.c1249 (neg2 b264) b32

theorem d5013 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 40 ∨ v 135 ∨ v 171 ∨ ¬ v 81 ∨ v 24 ∨ v 18 ∨ v 182 ∨ v 21 ∨ v 16 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b72 : ¬ v 72 := u9x0 (d4979 v h) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b73 : v 73 := u2x1 h.g10.c933 (neg2 b180)
  have b318 : ¬ v 318 := u3x0 h.g18.c1617 (neg2 b73) b24
  have b366 : ¬ v 366 := u3x0 h.g22.c1989 (neg2 b73) b24
  exact u14x14 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21

theorem d5014 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 135 ∨ v 207 ∨ v 171 ∨ v 26 ∨ ¬ v 81 ∨ v 25 ∨ v 24 ∨ v 18 ∨ v 182 ∨ v 21 ∨ v 16 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b136 : v 136 := u14x0 (d5013 v h) b40 b135 b171 (neg2 b81) b24 b18 b182 b21 b16 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b68 : v 68 := u4x2 (d4521 v h) (neg2 b136) b69 b67
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  exact u3x3 h.g12.c1047 (neg2 b208) (neg2 b95) b36

theorem d5015 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b25 : ¬ v 25 := u17x0 (d4997 v h) (neg2 b23) b444 (neg2 b22) (neg2 b17) b16 (neg2 b15) b14 (neg2 b13) b4 b6 b7 (neg2 b10) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b81 : v 81 := u15x0 (d5009 v h) b25 b19 b24 b18 b182 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b191 : ¬ v 191 := u2x0 h.g11.c964 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b29 : v 29 := u14x0 (d5012 v h) (neg2 b81) b25 (neg2 b23) b444 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b171 : ¬ v 171 := u4x0 (d4983 v h) b27 b26 b18
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b135 : ¬ v 135 := u9x0 (d5001 v h) b189 b31 b26 b27 b25 b224 b18 b20
  have b40 : v 40 := u19x0 (d5014 v h) b135 b207 b171 b26 (neg2 b81) b25 b24 b18 b182 b21 b16 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b138 : ¬ v 138 := u3x0 h.g9.c769 (neg2 b93) b18
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b338 : ¬ v 338 := u3x0 h.g20.c1776 (neg2 b85) b6
  have b290 : ¬ v 290 := u3x0 h.g16.c1404 (neg2 b85) b6
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b190 : v 190 := u6x1 h.g11.c974 b35 b191 b192 b193 b194
  have b73 : v 73 := u2x1 h.g11.c961 (neg2 b190)
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5016 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 18 ∨ v 40 ∨ v 81 ∨ v 29 ∨ v 444 ∨ ¬ v 22 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b366 : ¬ v 366 := u3x0 h.g22.c1991 (neg2 b75) b40
  have b318 : ¬ v 318 := u3x0 h.g18.c1619 (neg2 b75) b40
  have b229 : ¬ v 229 := u2x0 h.g12.c1111 b40
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b79 : v 79 := u2x1 h.g10.c890 (neg2 b171)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b135 : v 135 := u3x1 (d4996 v h) (neg2 b171) b18
  have b207 : v 207 := u11x2 (d4991 v h) (neg2 b171) b40 (neg2 b75) b29 b241 b18 b444 b20 (neg2 b5) (neg2 b2)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b507 : ¬ v 507 := u2x0 h.g29.c2539 (neg2 b79)
  have b615 : ¬ v 615 := u2x0 h.g39.c3464 (neg2 b79)
  have b619 : ¬ v 619 := u2x0 h.g39.c3506 (neg2 b79)
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b242 : ¬ v 242 := u3x0 h.g13.c1178 (neg2 b87) b29
  have b350 : ¬ v 350 := u3x0 h.g21.c1868 (neg2 b87) b29
  have b302 : ¬ v 302 := u3x0 h.g17.c1496 (neg2 b87) b29
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b300 : ¬ v 300 := u3x0 h.g17.c1482 (neg2 b75) b37
  have b348 : ¬ v 348 := u3x0 h.g21.c1854 (neg2 b75) b37
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b227 : ¬ v 227 := u2x0 h.g12.c1105 b38
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b226 : v 226 := u6x2 h.g12.c1112 b36 b225 b227 b228 b229
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b80 : v 80 := u2x1 h.g12.c1101 (neg2 b226)
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b27 : v 27 := u3x2 h.g10.c894 (neg2 b171) (neg2 b80)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1633 (neg2 b87) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b317 : ¬ v 317 := u5x4 (d4238 v h) b320 b321 b319 b318
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5017 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 102 ∨ v 18 ∨ v 40 ∨ ¬ v 75 ∨ v 444 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d5018 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 40 ∨ v 81 ∨ v 29 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b23 : ¬ v 23 := u11x0 (d5015 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u16x0 (d5016 v h) b18 b40 b81 b29 b444 (neg2 b22) b21 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b350 : ¬ v 350 := u3x0 h.g21.c1867 (neg2 b86) b21
  have b302 : ¬ v 302 := u3x0 h.g17.c1495 (neg2 b86) b21
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b135 : ¬ v 135 := u8x0 (d5017 v h) (neg2 b102) b18 b40 (neg2 b75) b444 (neg2 b5) (neg2 b2)
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b300 : ¬ v 300 := u3x0 h.g17.c1480 (neg2 b73) b21
  have b348 : ¬ v 348 := u3x0 h.g21.c1852 (neg2 b73) b21
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b221 : v 221 := u6x2 h.g12.c1098 b20 b220 b222 b223 b224
  have b63 : ¬ v 63 := u2x1 h.g8.c732 b72
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b80 : v 80 := u2x1 h.g12.c1087 (neg2 b221)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b349 : ¬ v 349 := u3x0 h.g21.c1861 (neg2 b80) b29
  have b301 : ¬ v 301 := u3x0 h.g17.c1489 (neg2 b80) b29
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u6x0 h.g21.c1840 b348 b349 b350 b351 b352
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d5019 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 18 ∨ ¬ v 75 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u2x0 h.g40.c3565 (neg2 b135)
  have b71 : ¬ v 71 := u2x0 h.g40.c3574 (neg2 b135)
  have b34 : v 34 := u3x2 h.g8.c749 (neg2 b135) (neg2 b75)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u3x3 h.g7.c611 (neg2 b67) (neg2 b75) b33

theorem d5020 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 135 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : v 171 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b137 : ¬ v 137 := u2x0 h.g41.c3718 (neg2 b171)
  have b138 : ¬ v 138 := u2x0 h.g41.c3726 (neg2 b171)
  have b78 : ¬ v 78 := u3x1 h.g10.c893 (neg2 b171) b6
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  exact u2x2 h.g8.c752 (neg2 b136) b78

theorem d5021 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 81 ∨ v 29 ∨ v 258 ∨ v 182 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b135 : ¬ v 135 := u4x0 (d5019 v h) (neg2 b18) (neg2 b75) (neg2 b17)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b255 : v 255 := u6x1 h.g14.c1236 b21 b256 b257 b258 b259
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b73 : ¬ v 73 := u2x1 h.g14.c1224 (neg2 b255)
  exact u2x2 h.g10.c933 (neg2 b180) b73

theorem d5022 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 29 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b23 : ¬ v 23 := u11x0 (d5015 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b18 : ¬ v 18 := u14x0 (d5021 v h) b81 b29 b258 b182 b20 b21 (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b40 : v 40 := u14x1 (d5018 v h) b18 b81 b29 (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b38 : ¬ v 38 := u4x2 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b40)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d5023 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 88 ∨ v 39 ∨ v 313 ∨ v 361 ∨ v 592 ∨ v 588 ∨ v 360 ∨ v 312 ∨ ¬ v 72 ∨ v 40 ∨ ¬ v 81 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b362 : ¬ v 362 := u3x0 h.g22.c1960 (neg2 b88) b39
  have b314 : ¬ v 314 := u3x0 h.g18.c1588 (neg2 b88) b39
  have b368 : ¬ v 368 := u3x0 h.g22.c2006 (neg2 b88) b40
  have b320 : ¬ v 320 := u3x0 h.g18.c1634 (neg2 b88) b40
  have b591 : ¬ v 591 := u2x0 h.g36.c3211 (neg2 b81)
  have b587 : ¬ v 587 := u2x0 h.g36.c3169 (neg2 b81)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  exact u9x9 (d4979 v h) (neg2 b72) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16

theorem d5024 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 88 ∨ v 39 ∨ v 34 ∨ v 331 ∨ v 283 ∨ v 620 ∨ v 616 ∨ v 440 ∨ v 366 ∨ v 330 ∨ v 282 ∨ v 40 ∨ ¬ v 81 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b368 : ¬ v 368 := u3x0 h.g22.c2006 (neg2 b88) b40
  have b332 : ¬ v 332 := u3x0 h.g19.c1734 (neg2 b88) b34
  have b284 : ¬ v 284 := u3x0 h.g15.c1362 (neg2 b88) b34
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b619 : ¬ v 619 := u2x0 h.g39.c3508 (neg2 b81)
  have b615 : ¬ v 615 := u2x0 h.g39.c3466 (neg2 b81)
  have b317 : ¬ v 317 := u5x0 (d4176 v h) (neg2 b81) b39 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b365 : ¬ v 365 := u5x1 (d4241 v h) b368 b369 b366 b367
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b618 : ¬ v 618 := u2x0 h.g39.c3494 b365
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b103 : ¬ v 103 := u4x0 (d4246 v h) b618 b615 b616
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d5025 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 206 ∨ v 170 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b87 : ¬ v 87 := u3x1 h.g13.c1178 (neg2 b242) b29
  have b207 : v 207 := u4x1 (d4950 v h) (neg2 b242) b170 b206
  exact u2x2 h.g12.c1036 (neg2 b207) b87

theorem d5026 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 39 ∨ v 34 ∨ v 242 ∨ v 313 ∨ v 331 ∨ v 283 ∨ v 361 ∨ v 620 ∨ v 616 ∨ v 592 ∨ v 588 ∨ v 440 ∨ v 330 ∨ v 282 ∨ v 360 ∨ v 312 ∨ ¬ v 72 ∨ v 240 ∨ v 241 ∨ v 40 ∨ ¬ v 81 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b102 : ¬ v 102 := u13x0 (d5023 v h) (neg2 b88) b39 b313 b361 b592 b588 b360 b312 (neg2 b72) b40 (neg2 b81) b16
  have b95 : ¬ v 95 := u15x0 (d5024 v h) (neg2 b88) b39 b34 b331 b283 b620 b616 b440 b366 b330 b282 b40 (neg2 b81) b16
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d5030 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 34 ∨ v 440 ∨ v 40 ∨ ¬ v 81 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b509 : ¬ v 509 := u3x0 h.g29.c2567 (neg2 b317) b40
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b329 : v 329 := u2x1 h.g26.c2271 (neg2 b442)
  exact u3x3 h.g29.c2570 (neg2 b510) (neg2 b329) b34

theorem d5031 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 242 ∨ v 313 ∨ v 331 ∨ v 283 ∨ v 361 ∨ v 256 ∨ v 330 ∨ v 282 ∨ v 360 ∨ v 312 ∨ ¬ v 135 ∨ v 170 ∨ v 40 ∨ ¬ v 81 ∨ v 258 ∨ v 21 ∨ v 16 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b88 : ¬ v 88 := u23x0 (d5026 v h) b39 b34 b242 b313 b331 b283 b361 b620 b616 b592 b588 b440 b330 b282 b360 b312 (neg2 b72) b240 b241 b40 (neg2 b81) b16
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b317 : ¬ v 317 := u6x0 (d5030 v h) b34 b440 b40 (neg2 b81) b16
  have b613 : ¬ v 613 := u2x0 h.g39.c3444 b317
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b510 : ¬ v 510 := u3x0 h.g29.c2575 (neg2 b365) b40
  have b441 : v 441 := u5x3 h.g26.c2274 b16 b439 b440 b442
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b281 : v 281 := u2x1 h.g25.c2268 (neg2 b441)
  exact u3x3 h.g29.c2562 (neg2 b509) (neg2 b281) b34

theorem d5032 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 18 ∨ v 40 ∨ ¬ v 81 ∨ v 29 ∨ v 23 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b70 : ¬ v 70 := u2x0 h.g40.c3565 (neg2 b135)
  have b71 : ¬ v 71 := u2x0 h.g40.c3574 (neg2 b135)
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b283 : ¬ v 283 := u3x0 h.g15.c1353 (neg2 b79) b18
  have b331 : ¬ v 331 := u3x0 h.g19.c1725 (neg2 b79) b18
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b35 : ¬ v 35 := u21x0 (d5031 v h) b242 b313 b331 b283 b361 b256 b330 b282 b360 b312 (neg2 b135) b170 b40 (neg2 b81) b258 b21 b16 (neg2 b13) (neg2 b5) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 h.g10.c895 (neg2 b81) b35
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d5033 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 40 ∨ ¬ v 81 ∨ v 29 ∨ v 23 ∨ v 444 ∨ v 20 ∨ v 21 ∨ v 16 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b170 : ¬ v 170 := u2x0 (d4961 v h) b18
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b135 : ¬ v 135 := u16x0 (d5032 v h) b18 b40 (neg2 b81) b29 b23 b444 b20 b21 b16 b14 (neg2 b13) b4 b7 (neg2 b5) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d4996 v h) b135 b18
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d5034 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 259 ∨ ¬ v 18 ∨ v 40 ∨ ¬ v 81 ∨ v 29 ∨ v 23 ∨ v 182 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b75 : ¬ v 75 := u4x2 (d5019 v h) (neg2 b135) (neg2 b18) (neg2 b17)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b240 : ¬ v 240 := u2x0 h.g13.c1151 b75
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b181 : v 181 := u6x2 h.g11.c946 b6 b180 b182 b183 b184
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b257 : v 257 := u6x3 h.g14.c1236 b21 b255 b256 b258 b259
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b86 : ¬ v 86 := u2x1 h.g14.c1228 (neg2 b257)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b35 : v 35 := u3x2 h.g10.c895 (neg2 b171) (neg2 b81)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  exact u23x23 (d5026 v h) (neg2 b88) b39 b34 b242 b313 b331 b283 b361 b620 b616 b592 b588 b440 b330 b282 b360 b312 (neg2 b72) b240 b241 b40 (neg2 b81) b16

theorem d5035 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 81 ∨ v 29 ∨ v 23 ∨ v 444 ∨ v 182 ∨ v 20 ∨ v 21 ∨ ¬ v 17 ∨ v 16 ∨ ¬ v 15 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b18 : v 18 := u16x0 (d5033 v h) b40 (neg2 b81) b29 b23 b444 b20 b21 b16 b14 (neg2 b13) b4 b6 b7 (neg2 b5) (neg2 b2)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b135 : ¬ v 135 := u18x0 (d5034 v h) b259 (neg2 b18) b40 (neg2 b81) b29 b23 b182 b20 b21 (neg2 b17) b16 b14 (neg2 b13) b4 b6 (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d5036 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 193 ∨ v 171 ∨ v 35 ∨ ¬ v 40 ∨ v 191 ∨ v 29 ∨ v 258 ∨ v 182 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ v 184 ∨ ¬ v 15 ∨ v 183 ∨ v 6 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b240 : ¬ v 240 := u2x0 h.g13.c1151 b75
  have b255 : ¬ v 255 := u2x0 h.g14.c1223 b75
  have b181 : v 181 := u6x2 h.g11.c946 b6 b180 b182 b183 b184
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b38 : ¬ v 38 := u4x2 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b40)
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b190 : ¬ v 190 := u2x0 h.g11.c961 b73
  exact u6x6 h.g11.c974 b35 b190 b191 b192 b193 b194

theorem d5037 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b23 : ¬ v 23 := u11x0 (d5015 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b81 : v 81 := u12x0 (d5022 v h) b29 (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b191 : ¬ v 191 := u2x0 h.g11.c964 (neg2 b81)
  have b40 : v 40 := u18x0 (d5035 v h) (neg2 b81) b29 b23 b444 b182 b20 b21 (neg2 b17) b16 (neg2 b15) b14 (neg2 b13) b4 b6 b7 (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b171 : ¬ v 171 := u3x0 h.g10.c895 (neg2 b81) b35
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b135 : ¬ v 135 := u17x0 (d5036 v h) b193 b171 b35 (neg2 b40) b191 b29 b258 b182 (neg2 b22) b20 b21 b184 (neg2 b15) b183 b6 (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5038 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 40 ∨ ¬ v 81 ∨ v 31 ∨ v 26 ∨ v 27 ∨ v 25 ∨ v 258 ∨ v 444 ∨ v 182 ∨ v 20 ∨ v 21 ∨ v 16 ∨ v 14 ∨ ¬ v 13 ∨ v 4 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b205 : ¬ v 205 := u2x0 h.g11.c1013 b74
  have b181 : v 181 := u6x2 h.g11.c946 b6 b180 b182 b183 b184
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b331 : ¬ v 331 := u3x0 h.g19.c1726 (neg2 b80) b26
  have b283 : ¬ v 283 := u3x0 h.g15.c1354 (neg2 b80) b26
  have b313 : ¬ v 313 := u3x0 h.g18.c1580 (neg2 b80) b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1952 (neg2 b80) b31
  have b94 : ¬ v 94 := u5x3 (d4869 v h) b373 b25 b31 (neg2 b80)
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b35 : ¬ v 35 := u21x0 (d5031 v h) b242 b313 b331 b283 b361 b256 b330 b282 b360 b312 (neg2 b135) b170 b40 (neg2 b81) b258 b21 b16 (neg2 b13) (neg2 b5) (neg2 b2)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u2x2 h.g13.c1188 (neg2 b244) b102

theorem d5039 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 79 ∨ v 19 ∨ v 18 ∨ v 135 ∨ v 27 ∨ v 444 ∨ v 20 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  exact u10x10 (d5007 v h) (neg2 b79) b27 b135 b336 b288 b19 b18 b444 b20 b6

theorem d5040 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 19 ∨ v 18 ∨ v 135 ∨ v 27 ∨ v 182 ∨ v 20 ∨ v 184 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b72 : ¬ v 72 := u9x0 (d5039 v h) (neg2 b79) b19 b18 b135 b27 b444 b20 b6
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b73 : v 73 := u2x1 h.g10.c933 (neg2 b180)
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  exact u10x10 (d5007 v h) (neg2 b79) b27 b135 b336 b288 b19 b18 b444 b20 b6

theorem d5041 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 620 ∨ v 440 ∨ v 289 ∨ v 337 ∨ v 155 ∨ v 336 ∨ v 288 ∨ v 19 ∨ v 135 ∨ v 40 ∨ ¬ v 81 ∨ v 27 ∨ v 444 ∨ v 20 ∨ v 16 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inl z))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b619 : ¬ v 619 := u2x0 h.g39.c3508 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b156 : ¬ v 156 := u2x0 h.g9.c826 (neg2 b81)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b317 : ¬ v 317 := u6x0 (d5030 v h) b34 b440 b40 (neg2 b81) b16
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b621 : ¬ v 621 := u2x0 h.g40.c3527 b317
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  have b104 : ¬ v 104 := u4x0 (d4247 v h) b621 b619 b620
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b338 : ¬ v 338 := u3x0 h.g20.c1776 (neg2 b85) b6
  have b290 : ¬ v 290 := u3x0 h.g16.c1404 (neg2 b85) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d5042 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 40 ∨ ¬ v 81 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b23 : ¬ v 23 := u11x0 (d5015 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b29 : v 29 := u11x0 (d5037 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b135 : ¬ v 135 := u19x0 (d5038 v h) b40 (neg2 b81) b31 b26 b27 b25 b258 b444 b182 b20 b21 b16 b14 (neg2 b13) b4 b6 (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b24 : v 24 := u19x7 (d5014 v h) b40 b135 b207 b171 b26 (neg2 b81) b25 b18 b182 b21 b16 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b79 : ¬ v 79 := u12x0 (d5040 v h) b19 b18 b135 b27 b182 b20 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b60 : ¬ v 60 := u2x1 h.g8.c729 b72
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b155 : ¬ v 155 := u2x0 h.g9.c823 b72
  have b205 : ¬ v 205 := u3x0 h.g11.c1024 (neg2 b73) b20
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b35 : ¬ v 35 := u20x0 (d5041 v h) b620 b440 b289 b337 b155 b336 b288 b19 b135 b40 (neg2 b81) b27 b444 b20 b16 (neg2 b13) b6 (neg2 b5) (neg2 b2)
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b172 : v 172 := u5x1 (d4230 v h) (neg2 b243) b35 b170 b171
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  exact u4x4 (d4521 v h) (neg2 b136) b69 b68 b67

theorem d5043 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 24 ∨ v 19 ∨ v 241 ∨ v 135 ∨ v 40 ∨ ¬ v 81 ∨ v 27 ∨ v 182 ∨ v 20 ∨ v 16 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b72 : ¬ v 72 := u9x0 (d4979 v h) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b60 : ¬ v 60 := u2x1 h.g8.c729 b72
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b155 : ¬ v 155 := u2x0 h.g9.c823 b72
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b73 : v 73 := u2x1 h.g10.c933 (neg2 b180)
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  exact u20x20 (d5041 v h) (neg2 b35) b620 b440 b289 b337 b155 b336 b288 b19 b135 b40 (neg2 b81) b27 b444 b20 b16 (neg2 b13) b6 (neg2 b5) (neg2 b2)

theorem d5044 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 81 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b29 : v 29 := u11x0 (d5037 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b23 : ¬ v 23 := u11x0 (d5015 v h) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b135 : ¬ v 135 := u19x0 (d5038 v h) b40 (neg2 b81) b31 b26 b27 b25 b258 b444 b182 b20 b21 b16 b14 (neg2 b13) b4 b6 (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b18 : v 18 := u13x0 (d5042 v h) b40 (neg2 b81) (neg2 b22) (neg2 b17) (neg2 b15) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b35 : ¬ v 35 := u16x0 (d5043 v h) b24 b19 b241 b135 b40 (neg2 b81) b27 b182 b20 b16 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b102 : ¬ v 102 := u8x0 (d4989 v h) b35 b40 b612 b508 b443 (neg2 b377) b444
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b136 : v 136 := u6x1 (d5002 v h) b173 b135 b171 b170 b6
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b68 : ¬ v 68 := u3x0 h.g7.c619 (neg2 b81) b33
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  exact u4x4 (d4521 v h) (neg2 b136) b69 b68 b67

theorem d5045 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 194 ∨ ¬ v 135 ∨ v 193 ∨ v 35 ∨ ¬ v 40 ∨ v 191 ∨ v 189 ∨ v 31 ∨ v 26 ∨ v 27 ∨ v 25 ∨ ¬ v 22 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u3x1 h.g8.c747 (neg2 b135) b18
  have b224 : v 224 := u9x6 (d5001 v h) (neg2 b135) b189 b31 b26 b27 b25 b18 b20
  have b190 : ¬ v 190 := u2x0 h.g11.c961 b73
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b38 : ¬ v 38 := u4x2 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b40)
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d5046 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 193 ∨ v 171 ∨ v 35 ∨ ¬ v 40 ∨ v 612 ∨ v 611 ∨ v 191 ∨ v 32 ∨ v 31 ∨ v 26 ∨ v 27 ∨ v 25 ∨ v 223 ∨ v 182 ∨ ¬ v 22 ∨ v 20 ∨ v 21 ∨ v 16 ∨ ¬ v 15 ∨ v 183 ∨ v 6 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b75 : ¬ v 75 := u3x1 h.g8.c749 (neg2 b135) b34
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b205 : ¬ v 205 := u2x0 h.g11.c1013 b74
  have b220 : ¬ v 220 := u2x0 h.g12.c1085 b74
  have b240 : ¬ v 240 := u2x0 h.g13.c1151 b75
  have b181 : v 181 := u6x2 h.g11.c946 b6 b180 b182 b183 b184
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b94 : ¬ v 94 := u5x3 (d4869 v h) b373 b25 b31 (neg2 b80)
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b206 : ¬ v 206 := u3x0 h.g12.c1032 (neg2 b79) b20
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b100 : ¬ v 100 := u3x1 h.g12.c1053 (neg2 b209) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b18 : v 18 := u14x0 (d5045 v h) b194 (neg2 b135) b193 b35 (neg2 b40) b191 b189 b31 b26 b27 b25 (neg2 b22) b20
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1633 (neg2 b87) b32
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b93 : ¬ v 93 := u14x0 (d4947 v h) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d5047 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 362 ∨ v 314 ∨ v 316 ∨ v 364 ∨ ¬ v 93 ∨ v 313 ∨ v 361 ∨ v 575 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : v 190 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u2x1 h.g11.c961 (neg2 b190)
  have b75 : ¬ v 75 := u2x1 h.g11.c962 (neg2 b190)
  have b312 : ¬ v 312 := u3x0 h.g18.c1571 (neg2 b73) b23
  have b360 : ¬ v 360 := u3x0 h.g22.c1943 (neg2 b73) b23
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 h.g34.c3040 (neg2 b93) b575 b576 b577 b578

theorem d5048 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 24 ∨ v 222 ∨ v 368 ∨ v 320 ∨ ¬ v 93 ∨ v 242 ∨ v 240 ∨ v 241 ∨ v 612 ∨ v 611 ∨ v 32 ∨ v 223 ∨ v 20 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b221 : ¬ v 221 := u2x0 h.g12.c1088 (neg2 b79)
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b220 : v 220 := u6x1 h.g12.c1098 b20 b221 b222 b223 b224
  have b74 : v 74 := u2x1 h.g12.c1085 (neg2 b220)
  have b318 : ¬ v 318 := u3x0 h.g18.c1618 (neg2 b74) b32
  have b366 : ¬ v 366 := u3x0 h.g22.c1990 (neg2 b74) b32
  exact u14x14 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21

end Cached8101.AsymSevenEight
