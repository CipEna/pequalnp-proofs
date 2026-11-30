import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup36

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16760 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 376 ∨ v 33 ∨ v 20 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b62 : ¬ v 62 := u8x3 (d14333 v h) b19 b476 (neg2 b377) b20 b475 b443 (neg2 b93)
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b27 : ¬ v 27 := u12x0 (d16431 v h) b444 b62 b443 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b20 (neg2 b376) (neg2 b18)
  exact u13x13 (d14056 v h) b444 b27 b19 (neg2 b3) b21 b443 b575 b20 b475 b476 b33 (neg2 b6) (neg2 b93)

theorem d16761 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 33 ∨ v 20 ∨ v 509 ∨ ¬ v 341 ∨ v 375 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b443 : v 443 := u7x0 (d16760 v h) (neg2 b376) b33 b20 b61 b69 b476
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b26 : v 26 := u31x5 (d16434 v h) b8 b574 b509 b572 (neg2 b63) b343 b342 b295 b294 (neg2 b74) (neg2 b73) (neg2 b72) b78 b80 (neg2 b36) (neg2 b29) (neg2 b101) b297 b345 b571 (neg2 b102) b94 (neg2 b92) (neg2 b17) (neg2 b3) b507 b20 b475 b508 b476
  have b88 : ¬ v 88 := u7x1 (d16380 v h) b37 b351 (neg2 b102) (neg2 b347) b349 b348
  have b34 : ¬ v 34 := u4x2 h.g5.c429 (neg2 b26) (neg2 b28) (neg2 b36)
  have b95 : v 95 := u10x2 (d16379 v h) b88 (neg2 b65) (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  exact u3x3 h.g9.c771 (neg2 b138) (neg2 b95) b34

theorem d16762 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 20 ∨ ¬ v 341 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b62 : ¬ v 62 := u8x3 (d14333 v h) b19 b476 (neg2 b377) b20 b475 b443 (neg2 b93)
  have b576 : v 576 := u9x3 (d5984 v h) b20 b475 (neg2 b93) b444 b476 b443 b575 b19
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b414 : ¬ v 414 := u3x0 (d10449 v h) (neg2 b138) (neg2 b445)
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b311 : v 311 := u5x0 (d10191 v h) b574 b572 b571 (neg2 b92)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d16763 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b20 : ¬ v 20 := u7x0 (d16759 v h) b614 (neg2 b341) b394 (neg2 b70) (neg2 b60) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b376 : v 376 := u6x0 (d16762 v h) b20 (neg2 b341) b61 b69 b476
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b33 : v 33 := u9x1 (d16761 v h) (neg2 b376) b20 b509 (neg2 b341) b375 b61 b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b378 : ¬ v 378 := u5x1 (d9932 v h) b61 b20 b457 b458
  have b576 : v 576 := u6x2 (d10205 v h) b24 (neg2 b317) b578 b575 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  exact u3x3 h.g35.c3061 (neg2 b576) (neg2 b62) b20

theorem d16764 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 570 ∨ v 34 ∨ v 8 ∨ ¬ v 293 ∨ v 508 ∨ v 507 ∨ ¬ v 6 ∨ v 572 ∨ ¬ v 92 ∨ v 4 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b570 : v 570 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b9 : v 9 := u3x2 h.g34.c2996 (neg2 b570) (neg2 b347)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  exact u6x6 (d10193 v h) b8 (neg2 b293) b574 b572 b571 (neg2 b92)

theorem d16765 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 477 ∨ v 394 ∨ v 508 ∨ ¬ v 70 ∨ ¬ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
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
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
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
  have b568 : ¬ v 568 := u5x0 (d16758 v h) b393 b7 b394 b1
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b570 : v 570 := u6x2 (d10185 v h) b7 (neg2 b293) b567 b568 (neg2 b91)
  have b509 : v 509 := u12x0 (d16764 v h) (neg2 b570) b34 b8 (neg2 b293) b508 b507 (neg2 b6) b572 (neg2 b92) b4 (neg2 b5)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b15 : v 15 := u3x2 h.g34.c2998 (neg2 b570) (neg2 b365)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b574 : ¬ v 574 := u3x0 h.g34.c3039 (neg2 b365) b16
  have b571 : v 571 := u6x4 (d10193 v h) b8 (neg2 b293) b574 b572 (neg2 b92)
  have b376 : ¬ v 376 := u3x1 h.g34.c3009 (neg2 b571) b4
  have b378 : ¬ v 378 := u3x1 h.g34.c3011 (neg2 b571) b8
  have b62 : ¬ v 62 := u5x0 (d9911 v h) b376 b8 b426 b425
  exact u2x2 h.g27.c2401 b378 b62

theorem d16766 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 33 ∨ ¬ v 347 ∨ v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16763 v h) b323 b61 b69 b476
  have b20 : ¬ v 20 := u7x0 (d16765 v h) (neg2 b477) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b443 : v 443 := u7x0 (d16760 v h) (neg2 b376) b33 b20 b61 b69 b476
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  exact u3x3 h.g35.c3078 (neg2 b578) (neg2 b347) b21

theorem d16767 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ ¬ v 347 ∨ v 20 ∨ ¬ v 293 ∨ v 575 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b21 : v 21 := u8x0 (d12745 v h) b19 (neg2 b293) (neg2 b347) b575 b443 b20 (neg2 b93)
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  exact u6x6 (d10193 v h) b8 (neg2 b293) b574 b572 b571 (neg2 b92)

theorem d16768 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b477 : v 477 := u5x0 (d16763 v h) b323 b61 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b20 : ¬ v 20 := u7x0 (d16765 v h) (neg2 b477) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b376 : v 376 := u7x0 (d16767 v h) (neg2 b347) b20 (neg2 b293) b575 b69 b476
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b33 : v 33 := u7x1 (d16766 v h) (neg2 b376) (neg2 b347) b323 b61 b69 b476
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b10 : v 10 := u3x2 h.g34.c3037 (neg2 b574) (neg2 b347)
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b21 : ¬ v 21 := u3x2 (d16353 v h) (neg2 b70) (neg2 b10)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b576 : ¬ v 576 := u3x1 (d11635 v h) b21 (neg2 b443)
  exact u6x6 (d10201 v h) (neg2 b293) b20 b576 b578 b575 (neg2 b93)

theorem d16769 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 33 ∨ v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u5x0 (d16768 v h) b323 b61 b69 b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16763 v h) b323 b61 b69 b476
  have b20 : ¬ v 20 := u7x0 (d16765 v h) (neg2 b477) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b443 : v 443 := u7x0 (d16760 v h) (neg2 b376) b33 b20 b61 b69 b476
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b31 : v 31 := u6x1 (d10108 v h) (neg2 b87) b364 (neg2 b359) b361 b360
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  exact u4x4 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36) (neg2 b39)

theorem d16770 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b509 : v 509 := u5x0 (d16768 v h) b323 b61 b69 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16763 v h) b323 b61 b69 b476
  have b20 : ¬ v 20 := u7x0 (d16765 v h) (neg2 b477) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b300 : ¬ v 300 := u2x0 h.g17.c1471 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b62 : ¬ v 62 := u8x3 (d14333 v h) b19 b476 (neg2 b377) b20 b475 b443 (neg2 b93)
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b458 : v 458 := u5x4 (d9932 v h) b61 (neg2 b378) b20 b457
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b27 : v 27 := u11x10 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b53 : ¬ v 53 := u4x3 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b52)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  exact u7x7 (d10039 v h) b53 (neg2 b90) (neg2 b299) b301 b300 b303 b304

theorem d16771 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1980 (neg2 b60)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16763 v h) b323 b61 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b20 : ¬ v 20 := u7x0 (d16765 v h) (neg2 b477) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b509 : v 509 := u5x0 (d16768 v h) b323 b61 b69 b476
  have b376 : v 376 := u5x0 (d16770 v h) b323 b61 b69 b476
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b33 : v 33 := u6x1 (d16769 v h) (neg2 b376) b323 b61 b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b88 : ¬ v 88 := u6x1 (d10118 v h) b40 (neg2 b365) b367 b366 b369
  exact u10x10 (d16379 v h) b88 (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)

theorem d16772 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 323 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  exact u5x5 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509) (neg2 b102)

theorem d16773 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b323 : v 323 := u4x0 (d16771 v h) b61 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16772 v h) (neg2 b323) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b570 : ¬ v 570 := u3x0 h.g34.c2992 (neg2 b323) b1
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b568 : v 568 := u6x4 (d10185 v h) b7 (neg2 b293) b570 b567 (neg2 b91)
  have b62 : ¬ v 62 := u3x1 h.g34.c2979 (neg2 b568) b7
  have b15 : v 15 := u3x2 h.g34.c2982 (neg2 b568) (neg2 b66)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b576 : v 576 := u8x4 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b476 b19 b20
  exact u3x3 h.g35.c3064 (neg2 b576) (neg2 b66) b24

theorem d16774 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 509 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b33 : v 33 := u4x0 (d16773 v h) b61 b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b323 : v 323 := u4x0 (d16771 v h) b61 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16772 v h) (neg2 b323) b69 b476
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b376 : v 376 := u6x0 (d16762 v h) b20 (neg2 b341) b61 b69 b476
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b305 : ¬ v 305 := u11x3 (d16505 v h) b208 b608 b207 b612 b610 b614 (neg2 b25) (neg2 b33) b607 (neg2 b75)
  have b78 : ¬ v 78 := u6x0 (d4425 v h) b26 b608 b414 b610 (neg2 b101)
  have b85 : ¬ v 85 := u5x4 (d10135 v h) b305 b546 b544 b543
  exact u10x10 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) b78 (neg2 b33) b159 b154

theorem d16775 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b33 : v 33 := u4x0 (d16773 v h) b61 b69 b476
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b323 : v 323 := u4x0 (d16771 v h) b61 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16772 v h) (neg2 b323) b69 b476
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b477 : v 477 := u5x0 (d16774 v h) b509 b61 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b376 : v 376 := u7x0 (d16767 v h) (neg2 b347) b20 (neg2 b293) b575 b69 b476
  have b378 : ¬ v 378 := u5x1 (d9932 v h) b61 b20 b457 b458
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  exact u3x3 h.g35.c3078 (neg2 b578) (neg2 b347) b21

theorem d16776 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b324 : ¬ v 324 := u2x0 h.g18.c1663 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b323 : v 323 := u4x0 (d16771 v h) b61 b69 b476
  have b20 : ¬ v 20 := u4x0 (d16772 v h) (neg2 b323) b69 b476
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b33 : v 33 := u4x0 (d16773 v h) b61 b69 b476
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b509 : v 509 := u4x0 (d16775 v h) b61 b69 b476
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b25 : ¬ v 25 := u4x0 h.g5.c423 (neg2 b28) (neg2 b33) (neg2 b36)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  exact u7x7 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327 (neg2 b323)

theorem d16777 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : ¬ v 323 := u4x1 (d16772 v h) (neg2 b20) b69 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : ¬ v 477 := u7x1 (d16765 v h) (neg2 b20) b394 b508 (neg2 b70) (neg2 b60) (neg2 b18)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b509 : ¬ v 509 := u7x3 (d10375 v h) b477 b476 b475 b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  exact u7x7 (d16759 v h) (neg2 b20) b614 (neg2 b341) b394 (neg2 b70) (neg2 b60) (neg2 b18)

theorem d16778 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 376 ∨ ¬ v 341 ∨ v 509 ∨ v 375 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b348 : ¬ v 348 := u2x0 h.g21.c1843 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b21 : ¬ v 21 := u18x0 (d16436 v h) b349 b337 b301 b289 b81 b58 b78 b80 (neg2 b62) (neg2 b70) b507 b20 b475 b508 (neg2 b376) (neg2 b18) b476
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b443 : v 443 := u27x0 (d16433 v h) b351 b337 b289 b80 (neg2 b62) (neg2 b36) (neg2 b29) (neg2 b101) (neg2 b6) b253 (neg2 b102) (neg2 b2) b94 b291 b339 (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) b207 (neg2 b91) b20 b475 (neg2 b376) (neg2 b18) b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b374 : ¬ v 374 := u4x0 (d10475 v h) (neg2 b70) b414 b413
  have b88 : ¬ v 88 := u7x1 (d16380 v h) b37 b351 (neg2 b102) (neg2 b347) b349 b348
  have b373 : ¬ v 373 := u3x1 (d9451 v h) (neg2 b411) (neg2 b70)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b26 : v 26 := u31x5 (d16434 v h) b8 b574 b509 b572 (neg2 b63) b343 b342 b295 b294 (neg2 b74) (neg2 b73) (neg2 b72) b78 b80 (neg2 b36) (neg2 b29) (neg2 b101) b297 b345 b571 (neg2 b102) b94 (neg2 b92) (neg2 b17) (neg2 b3) b507 b20 b475 b508 b476
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b34 : ¬ v 34 := u4x2 h.g5.c429 (neg2 b26) (neg2 b28) (neg2 b36)
  have b95 : v 95 := u10x2 (d16379 v h) b88 (neg2 b65) (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  exact u3x3 h.g9.c771 (neg2 b138) (neg2 b95) b34

theorem d16779 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 485 ∨ v 477 ∨ v 33 ∨ v 509 ∨ v 323 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b378 : v 378 := u7x0 (d16778 v h) (neg2 b376) (neg2 b341) b509 b375 b69 b476
  have b444 : v 444 := u8x3 (d6887 v h) (neg2 b378) (neg2 b93) b475 b576 b476 b19 b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b21 : ¬ v 21 := u11x1 (d16607 v h) (neg2 b93) (neg2 b17) b62 b19 b20 b443 (neg2 b376) b575 (neg2 b75) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u15x8 (d16658 v h) b33 b586 b614 (neg2 b36) b485 b299 (neg2 b61) (neg2 b341) (neg2 b17) b63 b207 (neg2 b376) (neg2 b60) (neg2 b18)
  have b34 : v 34 := u7x2 (d13734 v h) b299 b33 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91)
  have b568 : ¬ v 568 := u5x0 (d16758 v h) b393 b7 b394 b1
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b15 : v 15 := u6x0 (d10190 v h) (neg2 b317) b570 b567 b568 (neg2 b91)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d16780 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 28 ∨ ¬ v 87 ∨ v 443 ∨ v 614 ∨ ¬ v 341 ∨ v 20 ∨ ¬ v 61 ∨ ¬ v 101 ∨ ¬ v 36 ∨ ¬ v 102 ∨ v 291 ∨ v 339 ∨ v 336 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b27 : v 27 := u11x10 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : ¬ v 35 := u4x2 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b36)
  exact u5x5 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614 (neg2 b287)

theorem d16781 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 575 ∨ v 571 ∨ v 574 ∨ v 578 ∨ v 576 ∨ v 572 ∨ ¬ v 92 ∨ ¬ v 93 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b16 : v 16 := u6x1 (d10194 v h) (neg2 b317) b574 b572 b571 (neg2 b92)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d16782 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 61 ∨ ¬ v 138 ∨ ¬ v 91 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  exact u4x4 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91) (neg2 b35)

theorem d16783 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 477 ∨ v 509 ∨ v 323 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16782 v h) (neg2 b61) (neg2 b138) (neg2 b91) (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b550 : ¬ v 550 := u3x0 h.g32.c2780 (neg2 b341) b20
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b378 : v 378 := u7x0 (d16778 v h) (neg2 b376) (neg2 b341) b509 b375 b69 b476
  have b293 : ¬ v 293 := u7x5 (d15864 v h) b19 b20 (neg2 b61) b550 b578 (neg2 b378)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b574 : v 574 := u11x3 (d16781 v h) (neg2 b317) b575 b571 b578 b576 b572 (neg2 b92) (neg2 b93) (neg2 b17) (neg2 b3)
  have b33 : v 33 := u8x3 (d16779 v h) (neg2 b376) b485 b477 b509 b323 b69 b476
  have b8 : v 8 := u3x2 h.g34.c3036 (neg2 b574) (neg2 b341)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16784 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 509 ∨ v 323 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16782 v h) (neg2 b61) (neg2 b138) (neg2 b91) (neg2 b60)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b376 : ¬ v 376 := u6x0 (d16783 v h) b477 b509 b323 b69 b476
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b444 : v 444 := u15x0 (d16780 v h) (neg2 b28) (neg2 b87) b443 b614 (neg2 b341) b20 (neg2 b61) (neg2 b101) (neg2 b36) (neg2 b102) b291 b339 b336 b288
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  exact u11x11 (d16781 v h) (neg2 b317) b575 b571 b574 b578 b576 b572 (neg2 b92) (neg2 b93) (neg2 b17) (neg2 b3)

theorem d16785 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 376 ∨ ¬ v 293 ∨ ¬ v 347 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b378 : ¬ v 378 := u7x6 (d16665 v h) (neg2 b347) (neg2 b61) (neg2 b293) b21 b19 b20
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b575 : v 575 := u6x4 (d10201 v h) (neg2 b293) b20 b576 b578 (neg2 b93)
  have b443 : v 443 := u27x0 (d16433 v h) b351 b337 b289 b80 (neg2 b62) (neg2 b36) (neg2 b29) (neg2 b101) (neg2 b6) b253 (neg2 b102) (neg2 b2) b94 b291 b339 (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) b207 (neg2 b91) b20 b475 (neg2 b376) (neg2 b18) b476
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  exact u2x2 h.g26.c2284 (neg2 b443) b377

theorem d16787 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 293 ∨ ¬ v 347 ∨ v 394 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b21 : v 21 := u6x0 (d16785 v h) (neg2 b376) (neg2 b293) (neg2 b347) b69 b476
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b8 : v 8 := u6x0 (d10193 v h) (neg2 b293) b574 b572 b571 (neg2 b92)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b568 : ¬ v 568 := u5x0 (d16758 v h) b393 b7 b394 b1
  exact u6x6 (d10185 v h) b7 (neg2 b293) b570 b567 b568 (neg2 b91)

theorem d16788 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 323 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b477 : v 477 := u5x0 (d16784 v h) b509 b323 b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b376 : ¬ v 376 := u6x0 (d16787 v h) (neg2 b293) (neg2 b347) b394 b69 b476
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b575 : v 575 := u7x4 (d16767 v h) b376 (neg2 b347) b20 (neg2 b293) b69 b476
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b378 : ¬ v 378 := u3x1 h.g34.c3052 (neg2 b575) b20
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b458 : v 458 := u5x4 (d9935 v h) (neg2 b62) b377 b20 b457
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b27 : v 27 := u11x10 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  exact u4x4 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35) (neg2 b36)

theorem d16789 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 376 ∨ ¬ v 365 ∨ ¬ v 293 ∨ v 20 ∨ v 576 ∨ v 19 ∨ ¬ v 93 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b575 : v 575 := u6x4 (d10201 v h) (neg2 b293) b20 b576 b578 (neg2 b93)
  have b287 : ¬ v 287 := u4x1 (d11507 v h) b69 (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b66 : ¬ v 66 := u5x0 (d9951 v h) b377 b24 b473 b474
  exact u2x2 h.g37.c3247 b382 b66

theorem d16790 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 365 ∨ ¬ v 293 ∨ ¬ v 299 ∨ v 20 ∨ v 576 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 6 ∨ v 572 ∨ ¬ v 2 ∨ ¬ v 92 ∨ ¬ v 93 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b24 : v 24 := u9x0 (d16789 v h) (neg2 b376) (neg2 b365) (neg2 b293) b20 b576 b19 (neg2 b93) b69
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b574 : ¬ v 574 := u3x0 h.g34.c3039 (neg2 b365) b16
  have b8 : v 8 := u6x0 (d10193 v h) (neg2 b293) b574 b572 b571 (neg2 b92)
  have b10 : v 10 := u6x0 (d10195 v h) (neg2 b299) b574 b572 b571 (neg2 b92)
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d16791 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 28 ∨ ¬ v 87 ∨ v 443 ∨ v 445 ∨ ¬ v 614 ∨ v 337 ∨ v 289 ∨ ¬ v 101 ∨ ¬ v 36 ∨ v 291 ∨ v 339 ∨ v 336 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : v 27 := u11x10 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : ¬ v 35 := u4x2 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b36)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d16792 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16782 v h) (neg2 b61) (neg2 b138) (neg2 b91) (neg2 b60)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b336 : ¬ v 336 := u2x0 h.g20.c1753 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b288 : ¬ v 288 := u2x0 h.g16.c1381 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b376 : ¬ v 376 := u18x0 (d16790 v h) (neg2 b365) (neg2 b293) (neg2 b299) b20 b576 (neg2 b29) (neg2 b36) (neg2 b6) b572 (neg2 b2) (neg2 b92) (neg2 b93) (neg2 b5) (neg2 b17) (neg2 b3) (neg2 b18) b69
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b8 : ¬ v 8 := u21x0 (d16435 v h) b343 b342 b295 b294 (neg2 b73) (neg2 b57) b80 (neg2 b36) (neg2 b101) (neg2 b6) b297 b345 (neg2 b2) b94 (neg2 b5) (neg2 b3) b20 b475 (neg2 b18) b476
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u11x0 (d16404 v h) (neg2 b87) b343 b342 b295 b294 (neg2 b101) b345 b297 b475 b476
  have b364 : ¬ v 364 := u5x0 (d8669 v h) (neg2 b28) (neg2 b102) (neg2 b101) (neg2 b36)
  have b444 : v 444 := u14x0 (d16791 v h) (neg2 b28) (neg2 b87) b443 b445 (neg2 b614) b337 b289 (neg2 b101) (neg2 b36) b291 b339 b336 b288
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b571 : ¬ v 571 := u3x0 h.g34.c3011 (neg2 b378) b8
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b31 : ¬ v 31 := u4x1 h.g5.c441 (neg2 b28) (neg2 b36) (neg2 b39)
  exact u6x6 (d10108 v h) (neg2 b87) b31 b364 (neg2 b359) b361 b360

theorem d16793 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b509 : ¬ v 509 := u3x0 (d16792 v h) b69 b476
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b323 : v 323 := u4x1 (d16788 v h) b509 b69 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b61 : v 61 := u3x0 (d16776 v h) b69 b476
  have b612 : ¬ v 612 := u5x0 (d16782 v h) (neg2 b61) (neg2 b138) (neg2 b91) (neg2 b60)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b475 : ¬ v 475 := u5x0 (d12120 v h) (neg2 b173) b206 b208 b207
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b78 : ¬ v 78 := u6x0 (d4425 v h) b26 b608 b414 b610 (neg2 b101)
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b85 : v 85 := u10x0 (d12062 v h) (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) b78 (neg2 b33) b159 b154
  have b575 : v 575 := u11x1 (d16781 v h) (neg2 b317) b571 b574 b578 b576 b572 (neg2 b92) (neg2 b93) (neg2 b17) (neg2 b3)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  exact u3x3 h.g35.c3053 (neg2 b575) (neg2 b379) b21

theorem d16794 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b477 : v 477 := u3x0 (d16793 v h) b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b509 : ¬ v 509 := u3x0 (d16792 v h) b69 b476
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b323 : v 323 := u4x1 (d16788 v h) b509 b69 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b21 : v 21 := u6x0 (d16785 v h) (neg2 b376) (neg2 b293) (neg2 b347) b69 b476
  have b574 : v 574 := u6x2 (d10193 v h) b8 (neg2 b293) b572 b571 (neg2 b92)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  exact u3x3 h.g34.c3037 (neg2 b574) (neg2 b347) b10

theorem d16795 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b18 : v 18 := u3x0 (d15955 v h) b69 b476
  have b60 : v 60 := u3x0 (d16437 v h) b69 b476
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b70 : v 70 := u3x0 (d16757 v h) b69 b476
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b20 : ¬ v 20 := u3x0 (d16777 v h) b69 b476
  have b509 : ¬ v 509 := u3x0 (d16792 v h) b69 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : v 323 := u4x1 (d16788 v h) b509 b69 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b477 : v 477 := u3x0 (d16793 v h) b69 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b376 : ¬ v 376 := u3x0 (d16794 v h) b69 b476
  have b575 : v 575 := u7x4 (d16767 v h) b376 (neg2 b347) b20 (neg2 b293) b69 b476
  have b62 : ¬ v 62 := u5x0 (d9911 v h) b376 b8 b426 b425
  have b378 : ¬ v 378 := u3x1 h.g34.c3052 (neg2 b575) b20
  exact u2x2 h.g27.c2401 b378 b62

theorem d16796 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 36 ∨ v 444 ∨ v 398 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b10 : v 10 := u5x2 (d9913 v h) (neg2 b63) (neg2 b379) b430 b429
  have b9 : v 9 := u5x2 (d9721 v h) (neg2 b63) (neg2 b379) b397 b398
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d16798 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 317 ∨ ¬ v 9 ∨ ¬ v 59 ∨ v 342 ∨ v 539 ∨ v 5 ∨ ¬ v 8 ∨ v 346 ∨ v 345 ∨ v 444 ∨ v 410 ∨ ¬ v 341 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b15 : v 15 := u7x2 (d11549 v h) (neg2 b317) b410 b1 b542 (neg2 b84) b539
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  exact u2x2 h.g26.c2271 (neg2 b442) b329

theorem d16799 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 9 ∨ ¬ v 59 ∨ v 6 ∨ ¬ v 508 ∨ v 5 ∨ ¬ v 8 ∨ v 346 ∨ v 253 ∨ v 345 ∨ v 61 ∨ v 410 ∨ ¬ v 341 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u15x0 (d16798 v h) (neg2 b317) (neg2 b9) (neg2 b59) b342 b539 b5 (neg2 b8) b346 b345 b444 b410 (neg2 b341) b18 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  exact u7x7 (d11549 v h) (neg2 b317) b410 b15 b1 b542 (neg2 b84) b539

theorem d16800 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 6 ∨ ¬ v 508 ∨ v 5 ∨ ¬ v 8 ∨ v 346 ∨ ¬ v 102 ∨ v 253 ∨ v 345 ∨ v 614 ∨ v 61 ∨ v 323 ∨ ¬ v 341 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b373 : v 373 := u5x4 (d10304 v h) b5 (neg2 b377) b374 b375
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b317 : ¬ v 317 := u15x0 (d16799 v h) (neg2 b9) (neg2 b59) b6 (neg2 b508) b5 (neg2 b8) b346 b253 b345 b61 b410 (neg2 b341) b18 (neg2 b69)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d16801 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 508 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 8 ∨ v 346 ∨ ¬ v 102 ∨ v 253 ∨ v 345 ∨ v 614 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b275 : v 275 := u15x0 (d16800 v h) b6 (neg2 b508) b5 (neg2 b8) b346 (neg2 b102) b253 b345 b614 b61 b323 (neg2 b341) b18 (neg2 b69)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  exact u13x13 (d12995 v h) b414 b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)

theorem d16802 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 19 ∨ v 5 ∨ v 61 ∨ v 375 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d16803 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 5 ∨ v 36 ∨ v 61 ∨ v 481 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b8 : v 8 := u9x0 (d16796 v h) b36 b444 b398 (neg2 b341) (neg2 b20) b18 b509 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b77 : v 77 := u2x0 h.g18.c1656 (neg2 b63)
  have b6 : v 6 := u16x0 (d16801 v h) (neg2 b508) (neg2 b378) b5 (neg2 b8) b346 (neg2 b102) b253 b345 b614 b61 b323 b477 (neg2 b20) b18 b476
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b482 : v 482 := u4x3 (d9756 v h) b62 b25 b481
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b49 : v 49 := u2x1 h.g28.c2459 (neg2 b482)
  have b576 : v 576 := u8x0 (d16802 v h) b19 b5 b61 b375 b477 b18 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b580 : v 580 := u5x4 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b33 : ¬ v 33 := u9x4 (d11946 v h) (neg2 b49) (neg2 b39) (neg2 b3) (neg2 b16) (neg2 b6) b202 b79 (neg2 b77)
  have b612 : ¬ v 612 := u3x0 (d16183 v h) (neg2 b580) (neg2 b508)
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d16804 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 36 ∨ ¬ v 341 ∨ ¬ v 137 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b34 : ¬ v 34 := u11x6 (d13360 v h) (neg2 b341) b509 b345 b508 b346 b36 b343 (neg2 b137) b342 (neg2 b69)
  exact u3x3 h.g29.c2545 (neg2 b507) (neg2 b376) b34

theorem d16805 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 61 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b8 : v 8 := u9x0 (d16796 v h) b36 b444 b398 (neg2 b341) (neg2 b20) b18 b509 b476
  have b62 : ¬ v 62 := u6x0 (d16804 v h) b36 (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b5 : v 5 := u11x1 (d16803 v h) (neg2 b378) b36 b61 b481 b323 b477 (neg2 b20) b18 b509 b476
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b382 : ¬ v 382 := u5x1 (d9972 v h) b62 b32 b505 b506
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b82 : ¬ v 82 := u2x1 h.g37.c3253 b382
  have b78 : ¬ v 78 := u2x1 h.g37.c3249 b382
  have b58 : ¬ v 58 := u2x1 h.g37.c3248 b382
  have b83 : ¬ v 83 := u2x1 h.g37.c3254 b382
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b7 : v 7 := u7x0 (d10086 v h) (neg2 b84) b342 b343 (neg2 b341) b345 b346
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b291 : v 291 := u12x3 (d5052 v h) (neg2 b85) b292 b340 b339 b289 b337 b443 b336 b288 b444 b6
  exact u3x3 h.g16.c1412 (neg2 b291) (neg2 b93) b19

theorem d16806 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 508 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 390 ∨ v 426 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b35 : ¬ v 35 := u4x0 h.g6.c518 (neg2 b36) (neg2 b43) (neg2 b44)
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b33 : v 33 := u6x5 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275)
  have b34 : v 34 := u7x4 (d16054 v h) b37 b614 b586 (neg2 b63) (neg2 b281) b583
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d16807 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 426 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b378 : ¬ v 378 := u11x0 (d16806 v h) (neg2 b508) b5 b8 (neg2 b36) b61 b390 b426 (neg2 b20) b18 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b373 : ¬ v 373 := u19x1 (d14527 v h) b378 b297 b345 (neg2 b36) b18 b159 b476 b342 b294 (neg2 b75) (neg2 b73) b8 (neg2 b20) b475 (neg2 b85) (neg2 b2) b158 b148
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u7x7 (d12362 v h) (neg2 b374) b1 b475 b7 b540 b476 (neg2 b84)

theorem d16808 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 44 ∨ v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b576 : v 576 := u8x0 (d16802 v h) b19 b5 b61 b375 b477 b18 b476
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d16809 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 508 ∨ v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : v 425 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : ¬ v 35 := u10x0 (d16808 v h) (neg2 b44) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b476
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  exact u5x5 (d10121 v h) b35 (neg2 b335) b509 b508 b507

theorem d16810 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 377 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b1 : v 1 := u7x1 (d12362 v h) (neg2 b374) b475 b7 b540 b476 (neg2 b84)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d16811 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b508 : ¬ v 508 := u10x0 (d16807 v h) b5 b8 (neg2 b36) b61 b323 b426 (neg2 b20) b18 b476
  have b425 : ¬ v 425 := u11x0 (d16809 v h) b508 b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u5x1 (d9908 v h) b60 b8 b426 b425
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b208 : v 208 := u13x0 (d16810 v h) b58 b78 (neg2 b62) b5 b8 (neg2 b36) (neg2 b377) b375 (neg2 b341) (neg2 b20) b18 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b33 : v 33 := u15x9 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b373 : ¬ v 373 := u19x1 (d14527 v h) b378 b297 b345 (neg2 b36) b18 b159 b476 b342 b294 (neg2 b75) (neg2 b73) b8 (neg2 b20) b475 (neg2 b85) (neg2 b2) b158 b148
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  exact u7x7 (d12362 v h) (neg2 b374) b1 b475 b7 b540 b476 (neg2 b84)

theorem d16812 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 345 ∨ ¬ v 27 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 411 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 444 ∨ v 398 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b346 : v 346 := u11x2 (d14504 v h) b379 b298 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  exact u3x3 h.g21.c1835 (neg2 b346) (neg2 b99) b8

theorem d16813 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ v 345 ∨ ¬ v 378 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ v 477 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b10 : ¬ v 10 := u12x9 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 b507 b476
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b58 : ¬ v 58 := u9x2 (d15661 v h) b445 b10 b508 b444 b477 b60 b18 b476
  have b379 : ¬ v 379 := u11x4 (d15660 v h) b8 b10 (neg2 b341) b507 b411 (neg2 b378) b508 b444 b60 b18
  exact u7x7 (d10537 v h) b7 b379 (neg2 b341) b58 b70 b346 b345

theorem d16814 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 508 ∨ ¬ v 378 ∨ v 8 ∨ v 61 ∨ v 477 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b507 : ¬ v 507 := u2x0 h.g29.c2543 (neg2 b83)
  have b10 : v 10 := u11x1 (d15660 v h) b8 (neg2 b341) b507 (neg2 b379) b411 (neg2 b378) b508 b444 b60 b18
  exact u12x12 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 (neg2 b10) b507 b476

theorem d16815 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 102 ∨ v 337 ∨ v 336 ∨ v 339 ∨ v 422 ∨ ¬ v 335 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 377 ∨ ¬ v 85 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b340 : v 340 := u7x2 (d10081 v h) b6 (neg2 b85) b337 (neg2 b335) b339 b336
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d16816 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 540 ∨ v 149 ∨ v 337 ∨ v 373 ∨ v 336 ∨ v 330 ∨ v 282 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 158 ∨ v 339 ∨ v 422 ∨ ¬ v 335 ∨ ¬ v 44 ∨ ¬ v 378 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 377 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b6 : v 6 := u12x0 (d16815 v h) (neg2 b102) b337 b336 b339 b422 (neg2 b335) (neg2 b44) (neg2 b36) (neg2 b377) (neg2 b85) b60
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b34 : v 34 := u16x0 (d14243 v h) b158 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b7 : v 7 := u8x2 (d12363 v h) b1 b475 b540 b373 b476 (neg2 b378) (neg2 b84)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d16817 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 398 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b508 : ¬ v 508 := u14x0 (d16812 v h) b345 (neg2 b27) (neg2 b281) (neg2 b44) b411 (neg2 b5) b8 (neg2 b36) b444 b398 (neg2 b20) b18 b476
  have b208 : v 208 := u13x0 (d16813 v h) b508 b345 (neg2 b378) (neg2 b5) b8 (neg2 b36) b444 (neg2 b377) b477 b18 b509 b476
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b77 : v 77 := u2x0 h.g18.c1658 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b83 : ¬ v 83 := u9x0 (d16814 v h) b508 (neg2 b378) b8 b61 b477 b18 b509 b476
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b204 : ¬ v 204 := u2x0 h.g11.c1000 (neg2 b104)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b102 : ¬ v 102 := u22x0 (d16816 v h) b540 b149 b337 b373 b336 b330 b282 (neg2 b75) (neg2 b73) b158 b339 b422 (neg2 b335) (neg2 b44) (neg2 b378) (neg2 b5) (neg2 b36) (neg2 b377) (neg2 b20) b18 b476
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b10 : ¬ v 10 := u12x9 (d15598 v h) b509 b422 (neg2 b335) (neg2 b44) b477 b475 (neg2 b377) b60 b508 b507 b476
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b379 : ¬ v 379 := u11x4 (d15660 v h) b8 b10 (neg2 b341) b507 b411 (neg2 b378) b508 b444 b60 b18
  exact u2x2 h.g29.c2532 b379 (neg2 b81)

theorem d16818 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 378 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u11x9 (d13829 v h) b378 (neg2 b94) b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b69)
  exact u8x8 (d14960 v h) b6 (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60

theorem d16819 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 61 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b97 : v 97 := u2x1 h.g20.c1826 (neg2 b345)
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b91 : ¬ v 91 := u3x1 h.g20.c1827 (neg2 b345) b7
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  exact u8x8 (d15801 v h) b61 b17 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33) b18

theorem d16820 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b5 : v 5 := u10x0 (d16811 v h) b8 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u11x0 (d16817 v h) (neg2 b5) b8 (neg2 b36) b61 b398 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : ¬ v 508 := u11x0 (d16818 v h) b378 (neg2 b5) b8 (neg2 b36) b444 (neg2 b377) (neg2 b341) (neg2 b20) b18 b476
  have b208 : v 208 := u14x0 (d16819 v h) b508 b58 b78 (neg2 b62) (neg2 b5) b8 (neg2 b36) b61 (neg2 b341) (neg2 b20) b18 b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b101 : ¬ v 101 := u3x1 h.g21.c1837 (neg2 b346) b28
  exact u10x10 (d13595 v h) b101 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d16821 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 5 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b287 : ¬ v 287 := u2x1 h.g23.c2088 (neg2 b389)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b49) (neg2 b50)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d16822 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 411 ∨ ¬ v 102 ∨ v 508 ∨ v 5 ∨ v 33 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d16823 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 51 ∨ v 208 ∨ v 508 ∨ v 5 ∨ v 33 ∨ ¬ v 8 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b58 : ¬ v 58 := u9x2 (d15661 v h) b445 b10 b508 b444 b477 b60 b18 b476
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b25 : ¬ v 25 := u4x0 h.g5.c478 (neg2 b27) (neg2 b49) (neg2 b51)
  exact u10x10 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91

theorem d16824 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u10x0 (d16821 v h) b5 (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : v 19 := u8x1 (d16802 v h) b576 b5 b61 b375 b477 b18 b476
  have b411 : v 411 := u15x1 (d16822 v h) b576 (neg2 b102) b508 b5 b33 (neg2 b36) b444 (neg2 b377) b390 b477 (neg2 b20) b18 b509 b476
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  exact u3x3 h.g24.c2167 (neg2 b411) (neg2 b377) b6

theorem d16825 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b508 : ¬ v 508 := u10x0 (d16821 v h) b5 (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b576 : v 576 := u11x0 (d16824 v h) (neg2 b102) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b51 : ¬ v 51 := u14x1 (d16823 v h) (neg2 b576) b208 b508 b5 b33 (neg2 b8) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b276 : ¬ v 276 := u2x0 h.g15.c1296 (neg2 b65)
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b349 : v 349 := u7x4 (d10095 v h) b10 (neg2 b85) b352 (neg2 b347) b351 b348
  have b27 : v 27 := u5x1 (d10366 v h) (neg2 b335) b477 b476 b475
  have b45 : v 45 := u3x2 h.g21.c1863 (neg2 b349) (neg2 b82)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d16826 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : v 208 := u10x0 (d16825 v h) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b508 : ¬ v 508 := u10x0 (d16821 v h) b5 (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b576 : v 576 := u11x0 (d16824 v h) (neg2 b102) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b276 : ¬ v 276 := u2x0 h.g15.c1296 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b21 : v 21 := u7x2 (d15167 v h) (neg2 b374) b5 b443 b508 b444 b33
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d16827 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b508 : ¬ v 508 := u10x0 (d16821 v h) b5 (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b208 : v 208 := u10x0 (d16825 v h) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : ¬ v 102 := u10x0 (d16826 v h) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : v 576 := u8x0 (d16802 v h) b19 b5 b61 b375 b477 b18 b476
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b44 : ¬ v 44 := u10x1 (d16808 v h) (neg2 b35) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b476
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u6x0 (d15547 v h) b586 b37 b614 (neg2 b275) b33
  have b379 : ¬ v 379 := u8x5 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b377) b59
  exact u2x2 h.g29.c2527 b379 b63

theorem d16828 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 373 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 375 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u3x3 h.g24.c2167 (neg2 b411) (neg2 b377) b6

theorem d16829 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 544 ∨ v 414 ∨ v 373 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  exact u13x13 (d12995 v h) b414 b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)

theorem d16830 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 375 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b576 : v 576 := u12x0 (d16828 v h) b373 (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b6 : v 6 := u10x0 (d16829 v h) b544 b414 b373 (neg2 b378) (neg2 b8) b444 (neg2 b377) b18 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u8x8 (d13926 v h) b9 (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)

theorem d16831 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 102 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ v 375 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b508 : ¬ v 508 := u11x0 (d16830 v h) (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b373 : v 373 := u12x1 (d16828 v h) b576 (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : ¬ v 24 := u10x1 (d7191 v h) (neg2 b36) (neg2 b19) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444
  exact u12x12 (d12291 v h) b24 b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)

theorem d16832 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 6 ∨ ¬ v 576 ∨ v 154 ∨ ¬ v 347 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b544 : v 544 := u10x1 (d16829 v h) b6 b414 b373 (neg2 b378) (neg2 b8) b444 (neg2 b377) b18 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d16833 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 576 ∨ v 280 ∨ v 189 ∨ v 154 ∨ v 508 ∨ ¬ v 5 ∨ ¬ v 378 ∨ v 33 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b276 : ¬ v 276 := u2x0 h.g15.c1296 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b26 : v 26 := u12x0 (d16832 v h) b6 (neg2 b576) b154 (neg2 b347) (neg2 b378) (neg2 b8) b444 (neg2 b377) b477 b18 b476
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b10 : v 10 := u6x0 (d6855 v h) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u13x1 (d14003 v h) b27 (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b7 : v 7 := u16x10 (d13161 v h) b508 (neg2 b378) b9 b540 b373 b280 b33 b509 b279 b17 b444 (neg2 b137) b18 b276 (neg2 b69)
  exact u9x9 (d15060 v h) (neg2 b7) (neg2 b8) b540 (neg2 b10) b63 b373 b33 (neg2 b3) (neg2 b84)

theorem d16834 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ v 375 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b508 : ¬ v 508 := u11x0 (d16830 v h) (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b576 : v 576 := u14x0 (d16831 v h) (neg2 b102) (neg2 b5) (neg2 b378) (neg2 b8) (neg2 b36) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b509 b476
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b6 : v 6 := u17x0 (d16833 v h) (neg2 b576) b280 b189 b154 b508 (neg2 b5) (neg2 b378) b33 (neg2 b8) b444 (neg2 b377) b477 (neg2 b20) b18 b509 b476
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u3x3 h.g26.c2309 (neg2 b445) (neg2 b275) b17

theorem d16835 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 377 ∨ v 375 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b373 : v 373 := u12x1 (d16828 v h) b576 (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b102 : ¬ v 102 := u14x1 (d16831 v h) b576 (neg2 b5) (neg2 b378) (neg2 b8) (neg2 b36) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b509 b476
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  exact u3x3 (d11414 v h) (neg2 b243) (neg2 b19) (neg2 b173)

theorem d16836 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 243 ∨ ¬ v 576 ∨ v 26 ∨ ¬ v 347 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 444 ∨ ¬ v 377 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b154 : v 154 := u12x3 (d16832 v h) b26 b6 (neg2 b576) (neg2 b347) (neg2 b378) (neg2 b8) b444 (neg2 b377) b477 b18 b476
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  exact u5x5 (d10345 v h) b21 (neg2 b347) b445 b443 b444

theorem d16837 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 59 ∨ v 508 ∨ ¬ v 5 ∨ ¬ v 378 ∨ v 507 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 444 ∨ v 394 ∨ v 509 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u3x3 h.g26.c2309 (neg2 b445) (neg2 b275) b17

theorem d16838 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b5 : v 5 := u10x0 (d16827 v h) (neg2 b378) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u11x0 (d16830 v h) (neg2 b5) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b208 : v 208 := u13x0 (d16834 v h) (neg2 b5) (neg2 b378) (neg2 b8) (neg2 b36) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b329 : ¬ v 329 := u5x1 (d10361 v h) b26 b477 b476 b475
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b576 : v 576 := u13x0 (d16835 v h) (neg2 b5) (neg2 b378) (neg2 b8) (neg2 b36) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b509 b476
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b6 : ¬ v 6 := u12x0 (d16837 v h) b59 b508 (neg2 b5) (neg2 b378) b507 (neg2 b8) (neg2 b36) b444 b394 b509 b17
  have b544 : v 544 := u10x1 (d16829 v h) b6 b414 b373 (neg2 b378) (neg2 b8) b444 (neg2 b377) b18 (neg2 b69)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b243 : v 243 := u13x1 (d16836 v h) b6 (neg2 b576) b26 (neg2 b347) (neg2 b378) (neg2 b8) b444 (neg2 b377) b477 (neg2 b20) b18 b476
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3145 (neg2 b64) b38
  exact u6x6 (d10221 v h) (neg2 b281) b34 b586 (neg2 b95) b584 b583

theorem d16839 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : ¬ v 378 := u9x0 (d16838 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b508 : ¬ v 508 := u10x0 (d16821 v h) b5 (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  have b208 : v 208 := u10x0 (d16825 v h) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b102 : ¬ v 102 := u10x0 (d16826 v h) b5 (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b352 : v 352 := u7x2 (d10095 v h) b10 (neg2 b85) (neg2 b347) b349 b351 b348
  exact u3x3 h.g21.c1880 (neg2 b352) (neg2 b99) b10

theorem d16840 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 9 ∨ ¬ v 5 ∨ v 337 ∨ v 289 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b35 : ¬ v 35 := u5x1 (d14924 v h) (neg2 b91) (neg2 b208) (neg2 b36) (neg2 b173)
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d16841 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 347 ∨ v 9 ∨ v 349 ∨ v 58 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b351 : v 351 := u7x5 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b348
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b91 : ¬ v 91 := u3x1 h.g21.c1872 (neg2 b351) b9
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u9x9 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)

theorem d16842 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 208 ∨ ¬ v 29 ∨ v 9 ∨ ¬ v 5 ∨ v 378 ∨ v 33 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b123 : v 123 := u9x1 (d15098 v h) b58 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b35 : ¬ v 35 := u5x1 (d14924 v h) (neg2 b91) (neg2 b208) (neg2 b36) (neg2 b173)
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  have b6 : ¬ v 6 := u8x6 (d13623 v h) (neg2 b27) b95 b378 b252 (neg2 b29) (neg2 b5) b247
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d16843 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b36 : v 36 := u9x0 (d16805 v h) b61 b293 b323 b477 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b378 : ¬ v 378 := u9x0 (d16838 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b5 : v 5 := u9x0 (d16839 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b508 : ¬ v 508 := u13x0 (d16840 v h) b9 (neg2 b5) b337 b289 b58 (neg2 b62) (neg2 b8) (neg2 b36) b444 (neg2 b20) (neg2 b85) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b243 : v 243 := u12x0 (d16842 v h) (neg2 b208) (neg2 b29) b9 (neg2 b5) b378 b33 (neg2 b36) b444 (neg2 b20) (neg2 b85) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  exact u11x11 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)

theorem d16844 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 36 ∨ ¬ v 61 ∨ v 323 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b62 : ¬ v 62 := u6x0 (d16804 v h) b36 (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b444 : v 444 := u9x2 (d16796 v h) b8 b36 b398 (neg2 b341) (neg2 b20) b18 b509 b476
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b16 : v 16 := u3x2 h.g24.c2189 (neg2 b413) (neg2 b317)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b9 : v 9 := u5x2 (d9721 v h) (neg2 b63) (neg2 b379) b397 b398
  have b7 : v 7 := u8x2 (d12363 v h) b1 b475 b540 b373 b476 (neg2 b378) (neg2 b84)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d16845 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 444 ∨ v 5 ∨ ¬ v 8 ∨ ¬ v 378 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  exact u10x10 (d16829 v h) b6 b544 b414 b373 (neg2 b378) (neg2 b8) b444 (neg2 b377) b18 (neg2 b69)

theorem d16846 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 81 ∨ v 253 ∨ v 248 ∨ v 243 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b10 : ¬ v 10 := u6x2 (d11097 v h) (neg2 b100) (neg2 b8) b243 (neg2 b173) b81
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d16847 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 5 ∨ ¬ v 8 ∨ v 81 ∨ v 298 ∨ v 346 ∨ v 297 ∨ v 253 ∨ v 248 ∨ v 243 ∨ v 345 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b7 : v 7 := u12x0 (d13790 v h) b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u2x2 h.g11.c998 (neg2 b203) b55

theorem d16848 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 8 ∨ v 298 ∨ v 346 ∨ v 297 ∨ ¬ v 508 ∨ ¬ v 378 ∨ v 253 ∨ v 248 ∨ v 243 ∨ v 345 ∨ v 614 ∨ ¬ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b377 : v 377 := u16x0 (d16847 v h) b5 (neg2 b8) b81 b298 b346 b297 b253 b248 b243 b345 (neg2 b61) (neg2 b341) (neg2 b20) b138 b476
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b444 : v 444 := u11x1 (d16845 v h) (neg2 b377) b5 (neg2 b8) (neg2 b378) (neg2 b61) b390 b477 (neg2 b20) b18 b476
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b7 : ¬ v 7 := u4x0 h.g0.c22 (neg2 b15) (neg2 b8) (neg2 b16)
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d16849 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b62 : ¬ v 62 := u6x0 (d16804 v h) b36 (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b8 : v 8 := u9x0 (d16844 v h) b36 (neg2 b61) b323 (neg2 b341) (neg2 b20) b18 b509 b476
  have b5 : v 5 := u18x0 (d16848 v h) (neg2 b8) b298 b346 b297 (neg2 b508) (neg2 b378) b253 b248 b243 b345 b614 (neg2 b61) b323 b477 (neg2 b20) b18 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b486 : v 486 := u5x4 (d9952 v h) b62 (neg2 b376) b485 b26
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  exact u5x5 (d9972 v h) b62 (neg2 b382) b32 b505 b506

theorem d16850 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 28 ∨ v 576 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 8 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b444 : v 444 := u10x6 (d14682 v h) b576 b411 (neg2 b208) (neg2 b27) b18 b476 b8 b475 (neg2 b69)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b311 : ¬ v 311 := u5x1 (d10277 v h) b39 b614 b612 (neg2 b102)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d16851 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 540 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b378 : ¬ v 378 := u9x0 (d16850 v h) b28 b576 (neg2 b35) (neg2 b508) b8 b477 b18 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b25 : ¬ v 25 := u6x1 (d15911 v h) (neg2 b508) (neg2 b173) (neg2 b61) (neg2 b33) b476
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b101 : ¬ v 101 := u3x1 h.g21.c1837 (neg2 b346) b28
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b1 : ¬ v 1 := u10x2 (d14247 v h) b101 b7 b8 (neg2 b3) b217 (neg2 b72) (neg2 b57) b80 b212
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  have b39 : v 39 := u10x0 (d14176 v h) b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d16852 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 444 ∨ ¬ v 281 ∨ ¬ v 61 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  exact u8x8 (d13446 v h) (neg2 b281) b576 b444 b18 b443 b575 b19 (neg2 b93)

theorem d16853 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 281 ∨ ¬ v 378 ∨ v 508 ∨ v 373 ∨ v 540 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : v 19 := u6x0 (d16852 v h) b444 (neg2 b281) (neg2 b61) b18 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b507 : v 507 := u5x4 (d10121 v h) b35 (neg2 b335) b509 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b7 : ¬ v 7 := u5x3 (d5714 v h) (neg2 b507) (neg2 b378) (neg2 b376) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d16854 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ v 614 ∨ ¬ v 102 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 2 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b389 : v 389 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b35 : ¬ v 35 := u4x0 h.g6.c518 (neg2 b36) (neg2 b43) (neg2 b44)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b33 : v 33 := u6x5 (d15402 v h) b35 (neg2 b173) (neg2 b275) b614 (neg2 b61)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d16855 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 102 ∨ ¬ v 378 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b389 : ¬ v 389 := u11x0 (d16854 v h) b614 (neg2 b102) (neg2 b281) (neg2 b44) (neg2 b378) b5 (neg2 b36) (neg2 b61) (neg2 b2) b476
  have b377 : ¬ v 377 := u5x1 (d9717 v h) (neg2 b61) b390 b5 b389
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b34 : v 34 := u9x4 (d13367 v h) (neg2 b345) (neg2 b22) b8 (neg2 b36) b78 (neg2 b93) b159 (neg2 b75)
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  exact u6x6 (d9824 v h) b78 (neg2 b76) b163 b162 b42 b164

theorem d16856 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 102 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 378 ∨ v 508 ∨ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 2 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b614 : v 614 := u11x1 (d16854 v h) (neg2 b389) (neg2 b102) (neg2 b281) (neg2 b44) (neg2 b378) b5 (neg2 b36) (neg2 b61) (neg2 b2) b476
  have b35 : ¬ v 35 := u4x0 h.g6.c518 (neg2 b36) (neg2 b43) (neg2 b44)
  have b507 : v 507 := u7x2 (d12906 v h) (neg2 b614) b477 b475 b508 b509 b476
  exact u3x3 h.g29.c2546 (neg2 b507) (neg2 b377) b35

theorem d16857 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 378 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b508 : ¬ v 508 := u9x0 (d16851 v h) b540 b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : v 208 := u13x0 (d16855 v h) (neg2 b102) (neg2 b378) b5 b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b377 : ¬ v 377 := u14x0 (d16856 v h) (neg2 b102) (neg2 b281) (neg2 b44) (neg2 b378) b508 b5 (neg2 b36) (neg2 b61) b390 b477 (neg2 b2) b509 b476
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d16858 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b508 : ¬ v 508 := u9x0 (d16851 v h) b540 b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b102 : ¬ v 102 := u12x0 (d16857 v h) (neg2 b378) b5 b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b507 : ¬ v 507 := u5x2 (d10491 v h) b445 b443 (neg2 b243) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d16859 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 102 ∨ v 349 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 508 ∨ v 123 ∨ v 118 ∨ v 8 ∨ ¬ v 36 ∨ v 348 ∨ v 342 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b351 : v 351 := u6x4 (d10091 v h) b90 b352 (neg2 b347) b349 b348
  have b21 : v 21 := u3x2 h.g21.c1874 (neg2 b351) (neg2 b93)
  have b25 : v 25 := u8x5 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) (neg2 b62) (neg2 b69)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d16860 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 349 ∨ v 307 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 508 ∨ v 123 ∨ v 118 ∨ v 540 ∨ v 8 ∨ ¬ v 36 ∨ v 348 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 306 ∨ ¬ v 76 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : v 208 := u21x0 (d16859 v h) (neg2 b102) b349 b58 b78 (neg2 b62) b508 b123 b118 b8 (neg2 b36) b348 b342 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b341) (neg2 b20) b18 b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b33 : v 33 := u15x9 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b96 : v 96 := u5x0 (d10042 v h) b310 (neg2 b305) b307 b306
  have b30 : v 30 := u6x0 (d10043 v h) (neg2 b94) b310 (neg2 b305) b307 b306
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b46 : ¬ v 46 := u4x3 h.g5.c464 (neg2 b27) (neg2 b30) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  exact u6x6 (d9824 v h) b78 (neg2 b76) b163 b162 b42 b164

theorem d16861 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 390 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b508 : ¬ v 508 := u9x0 (d16851 v h) b540 b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b378 : ¬ v 378 := u11x0 (d16858 v h) b5 b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b102 : ¬ v 102 := u25x0 (d16860 v h) b349 b307 b58 b78 (neg2 b62) b508 b123 b118 b540 b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  exact u3x3 h.g21.c1835 (neg2 b346) (neg2 b99) b8

theorem d16862 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : v 28 := u9x1 (d16850 v h) (neg2 b378) b576 (neg2 b35) (neg2 b508) b8 b477 b18 b476
  exact u4x4 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35) (neg2 b36)

theorem d16863 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 286 ∨ ¬ v 102 ∨ v 614 ∨ v 507 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 406 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b42 : ¬ v 42 := u4x2 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b44)
  have b59 : ¬ v 59 := u4x0 (d9743 v h) b449 b450 b17
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b283 : v 283 := u6x3 (d10014 v h) b89 (neg2 b281) b286 b282 b285
  have b47 : ¬ v 47 := u4x3 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b381 : ¬ v 381 := u5x1 (d9724 v h) b59 b406 b405 b13
  exact u2x2 h.g33.c2956 b381 (neg2 b82)

theorem d16864 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 208 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 406 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b35 : v 35 := u14x0 (d16863 v h) b286 (neg2 b102) b614 b507 b508 (neg2 b281) (neg2 b44) (neg2 b36) (neg2 b61) b406 b18 b509 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d16865 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 31 ∨ ¬ v 444 ∨ ¬ v 102 ∨ v 614 ∨ ¬ v 101 ∨ v 507 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 406 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b286 : v 286 := u14x1 (d16863 v h) b35 (neg2 b102) b614 b507 b508 (neg2 b281) (neg2 b44) (neg2 b36) (neg2 b61) b406 b18 b509 (neg2 b69)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b26 : v 26 := u3x2 h.g15.c1375 (neg2 b286) (neg2 b101)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d16866 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 406 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b27 : ¬ v 27 := u14x0 (d16864 v h) b208 b508 (neg2 b281) (neg2 b44) (neg2 b5) (neg2 b36) (neg2 b61) b406 b477 (neg2 b20) b18 b509 b476
  have b335 : ¬ v 335 := u5x0 (d10366 v h) b27 b477 b476 b475
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b35 : v 35 := u16x0 (d16865 v h) (neg2 b31) (neg2 b444) (neg2 b102) b614 (neg2 b101) b507 b508 (neg2 b281) (neg2 b44) (neg2 b36) (neg2 b61) b406 b18 b509 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44)
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d16867 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 35 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : v 19 := u6x0 (d16852 v h) b444 (neg2 b281) (neg2 b61) b18 (neg2 b69)
  have b507 : v 507 := u5x4 (d10121 v h) b35 (neg2 b335) b509 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  exact u5x5 (d10056 v h) b89 (neg2 b317) b318 b319 b321

theorem d16868 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 406 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : v 208 := u13x0 (d16866 v h) b508 (neg2 b281) (neg2 b44) (neg2 b5) (neg2 b36) (neg2 b61) b406 b477 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b444 : v 444 := u11x0 (d16867 v h) b35 (neg2 b102) b508 (neg2 b281) (neg2 b44) (neg2 b61) (neg2 b20) b18 b509 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d10364 v h) (neg2 b359) b31 b477 b476 b475

theorem d16869 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 378 ∨ v 8 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b5 : v 5 := u10x0 (d16861 v h) b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b508 : ¬ v 508 := u9x0 (d16862 v h) (neg2 b378) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b208 : v 208 := u13x0 (d16866 v h) b508 (neg2 b281) (neg2 b44) (neg2 b5) (neg2 b36) (neg2 b61) b406 b477 (neg2 b20) b18 b509 b476
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u14x0 (d16868 v h) (neg2 b102) b508 (neg2 b281) (neg2 b44) (neg2 b5) (neg2 b36) (neg2 b61) b406 b477 (neg2 b20) b18 b509 b476
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u7x1 (d13987 v h) b576 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b4 : v 4 := u12x8 (d13841 v h) (neg2 b378) b34 (neg2 b36) (neg2 b208) b476 b159 b8 b19 b18 (neg2 b20) (neg2 b69)
  have b544 : ¬ v 544 := u7x0 (d14000 v h) b158 (neg2 b444) (neg2 b20) b34 (neg2 b36) b159
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : ¬ v 374 := u5x1 (d15476 v h) (neg2 b305) (neg2 b413) (neg2 b2) (neg2 b4)
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d16870 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b5 : v 5 := u10x0 (d16861 v h) b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b508 : ¬ v 508 := u9x0 (d16862 v h) (neg2 b378) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b208 : v 208 := u13x0 (d16866 v h) b508 (neg2 b281) (neg2 b44) (neg2 b5) (neg2 b36) (neg2 b61) b406 b477 (neg2 b20) b18 b509 b476
  have b102 : ¬ v 102 := u10x0 (d16869 v h) (neg2 b378) b8 b293 b323 b477 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b507 : ¬ v 507 := u5x4 (d10495 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u7x1 (d13987 v h) b576 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b63 : ¬ v 63 := u7x3 (d16054 v h) b37 b614 b586 b34 (neg2 b281) b583
  exact u2x2 h.g29.c2527 b379 b63

theorem d16871 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 62 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b540 : v 540 := u9x1 (d16851 v h) (neg2 b508) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  exact u3x3 h.g31.c2682 (neg2 b540) (neg2 b62) b7

theorem d16872 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 102 ∨ v 508 ∨ v 349 ∨ v 307 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 36 ∨ v 348 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 306 ∨ ¬ v 76 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b345 : v 345 := u7x5 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b346
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b92 : ¬ v 92 := u3x1 h.g20.c1828 (neg2 b345) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b91 : ¬ v 91 := u3x1 h.g20.c1827 (neg2 b345) b7
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u25x25 (d16860 v h) (neg2 b102) b349 b307 b58 b78 (neg2 b62) b508 b123 b118 b540 b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476

theorem d16873 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 508 ∨ v 349 ∨ v 307 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 8 ∨ ¬ v 36 ∨ v 348 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 306 ∨ ¬ v 76 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : v 208 := u23x0 (d16872 v h) (neg2 b102) b508 b349 b307 b58 b78 (neg2 b62) b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u25x25 (d16860 v h) (neg2 b102) b349 b307 b58 b78 (neg2 b62) b508 b123 b118 b540 b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476

theorem d16874 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u10x0 (d16861 v h) b8 (neg2 b36) (neg2 b61) b390 b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u9x0 (d16870 v h) b8 b293 b323 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b508 : ¬ v 508 := u10x0 (d16871 v h) (neg2 b62) (neg2 b5) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b102 : ¬ v 102 := u22x0 (d16873 v h) b508 b349 b307 b58 b78 (neg2 b62) b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b346 : v 346 := u7x6 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b345
  have b98 : ¬ v 98 := u3x1 h.g20.c1834 (neg2 b346) b7
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  exact u15x15 (d13431 v h) b98 b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)

theorem d16875 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 576 ∨ v 19 ∨ ¬ v 508 ∨ ¬ v 378 ∨ v 33 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b444 : v 444 := u7x1 (d13987 v h) b576 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  exact u10x10 (d15512 v h) (neg2 b173) (neg2 b27) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b33 b476

theorem d16876 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b7 : v 7 := u9x0 (d16875 v h) b576 b19 (neg2 b508) (neg2 b378) b33 b477 b18 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b10 : v 10 := u10x4 (d14437 v h) b243 b4 b34 (neg2 b36) b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b149 : v 149 := u16x5 (d14243 v h) b34 b158 b4 (neg2 b36) (neg2 b102) (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d16877 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 243 ∨ v 5 ∨ ¬ v 102 ∨ v 614 ∨ v 508 ∨ ¬ v 378 ∨ v 33 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 20 ∨ v 252 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b275 : ¬ v 275 := u6x2 (d15402 v h) b35 (neg2 b173) b614 (neg2 b61) b33
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d16878 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 576 ∨ v 373 ∨ v 540 ∨ ¬ v 378 ∨ v 375 ∨ ¬ v 341 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u5x5 (d10501 v h) b414 b413 (neg2 b374) (neg2 b69) (neg2 b137)

theorem d16879 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 5 ∨ ¬ v 102 ∨ v 614 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : v 35 := u16x0 (d16877 v h) b243 b5 (neg2 b102) b614 b508 (neg2 b378) b33 (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b20) b252 b509 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b7 : v 7 := u9x0 (d16878 v h) b576 b373 b540 (neg2 b378) b375 (neg2 b341) b18 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b10 : v 10 := u10x4 (d14437 v h) b243 b4 b34 (neg2 b36) b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b63 : v 63 := u9x4 (d15060 v h) (neg2 b7) (neg2 b8) b540 (neg2 b10) b373 b33 (neg2 b3) (neg2 b84)
  have b444 : v 444 := u9x6 (d13753 v h) b575 b21 b508 b576 b19 b443 b507 (neg2 b93)
  exact u3x3 h.g26.c2304 (neg2 b444) (neg2 b63) b21

theorem d16880 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 102 ∨ v 614 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b243 : v 243 := u15x0 (d16879 v h) b5 (neg2 b102) b614 b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b509 b476
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b7 : v 7 := u9x0 (d16878 v h) b576 b373 b540 (neg2 b378) b375 (neg2 b341) b18 b476
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d16881 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 5 ∨ ¬ v 102 ∨ v 614 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 398 ∨ v 394 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b275 : ¬ v 275 := u6x2 (d15402 v h) b35 (neg2 b173) b614 (neg2 b61) b33
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b59 : ¬ v 59 := u4x0 (d9743 v h) b449 b450 b17
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b10 : v 10 := u10x4 (d14437 v h) b243 b4 b34 (neg2 b36) b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d16882 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 378 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u8x0 (d16874 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u9x0 (d16876 v h) (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b5 : v 5 := u14x0 (d16880 v h) (neg2 b102) b614 b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b509 b476
  have b35 : v 35 := u15x0 (d16881 v h) (neg2 b5) (neg2 b102) b614 b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b398 b394 (neg2 b20) b18 b509 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b411 : ¬ v 411 := u5x0 (d14092 v h) b7 (neg2 b378) (neg2 b137) (neg2 b69)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b27 : ¬ v 27 := u4x0 h.g5.c437 (neg2 b31) (neg2 b35) (neg2 b39)
  exact u6x6 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d16883 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ v 118 ∨ v 576 ∨ ¬ v 35 ∨ v 123 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b7 : v 7 := u9x0 (d16878 v h) b576 b373 b540 (neg2 b378) b375 (neg2 b341) b18 b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b58 : ¬ v 58 := u11x0 (d14493 v h) b508 b540 b373 b1 (neg2 b21) b476 b33 (neg2 b20) b475 (neg2 b84)
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  exact u18x18 (d14474 v h) (neg2 b98) b9 b18 b584 b37 (neg2 b36) b540 b10 b508 b349 b301 b78 b539 (neg2 b61) b33 (neg2 b20) (neg2 b85) (neg2 b69)

theorem d16884 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u8x0 (d16874 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u9x0 (d16876 v h) (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b102 : ¬ v 102 := u9x0 (d16882 v h) (neg2 b378) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b5 : v 5 := u18x0 (d16883 v h) (neg2 b27) b118 b576 (neg2 b35) b123 (neg2 b21) (neg2 b29) b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b476
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b444 : v 444 := u7x1 (d13987 v h) b576 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b63 : ¬ v 63 := u7x3 (d16054 v h) b37 b614 b586 b34 (neg2 b281) b583
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d16885 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 79 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u5x0 (d14924 v h) (neg2 b35) (neg2 b208) (neg2 b36) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b114 : v 114 := u9x2 (d15098 v h) b58 b123 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b100 : ¬ v 100 := u2x1 h.g7.c668 (neg2 b114)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : v 7 := u11x7 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b475 b476 (neg2 b84)
  have b5 : v 5 := u10x3 (d14777 v h) b79 (neg2 b57) (neg2 b72) (neg2 b7) (neg2 b8) b100 b182 b6 b177
  exact u5x5 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)

theorem d16886 (v : Nat → Prop) (h : Inputs v) : v 124 ∨ v 123 ∨ v 540 ∨ v 355 ∨ v 307 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 342 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 354 ∨ v 306 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : ¬ v 124 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b114 : v 114 := u9x2 (d15098 v h) b58 b123 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b310 : ¬ v 310 := u3x0 h.g17.c1554 (neg2 b99) b12
  have b358 : ¬ v 358 := u3x0 h.g21.c1926 (neg2 b99) b12
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b539 : v 539 := u5x3 (d10127 v h) b305 b542 b540 (neg2 b84)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  exact u7x7 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b345 b346

theorem d16887 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 367 ∨ v 355 ∨ v 319 ∨ v 307 ∨ v 81 ∨ v 79 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b124 : v 124 := u19x0 (d16886 v h) b123 b540 b355 b307 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) b342 (neg2 b75) (neg2 b73) b354 b306 (neg2 b341) (neg2 b20) b18 (neg2 b69)
  have b102 : ¬ v 102 := u2x1 h.g8.c696 (neg2 b124)
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b7 : v 7 := u11x7 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b475 b476 (neg2 b84)
  have b100 : ¬ v 100 := u5x1 (d10255 v h) b317 b604 b603 b606
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d16888 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 124 ∨ ¬ v 208 ∨ v 355 ∨ v 307 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 342 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 354 ∨ v 306 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : v 123 := u19x1 (d16886 v h) b124 b540 b355 b307 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) b342 (neg2 b75) (neg2 b73) b354 b306 (neg2 b341) (neg2 b20) b18 (neg2 b69)
  exact u2x2 h.g8.c692 (neg2 b123) b91

theorem d16889 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 208 ∨ ¬ v 5 ∨ v 355 ∨ v 307 ∨ v 81 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b7 : v 7 := u19x0 (d16888 v h) b124 (neg2 b208) b355 b307 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) b342 (neg2 b75) (neg2 b73) b354 b306 (neg2 b341) (neg2 b20) b18 (neg2 b69)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b10 : v 10 := u9x6 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b9 (neg2 b8)
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  exact u11x11 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)

theorem d16890 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u8x0 (d16843 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b36 : v 36 := u8x0 (d16849 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u8x0 (d16874 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b378 : ¬ v 378 := u8x0 (d16884 v h) b293 b323 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b508 : ¬ v 508 := u10x0 (d16885 v h) b79 b58 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b20) b138 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b5 : v 5 := u17x0 (d16887 v h) b367 b355 b319 b307 b81 b79 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b341) (neg2 b20) b18 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b102 : ¬ v 102 := u16x0 (d16889 v h) (neg2 b208) (neg2 b5) b355 b307 b81 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b341) (neg2 b20) b18 (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  exact u11x11 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)

theorem d16891 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b62 : ¬ v 62 := u6x0 (d16804 v h) b36 (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b8 : v 8 := u9x0 (d16796 v h) b36 b444 b398 (neg2 b341) (neg2 b20) b18 b509 b476
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b5 : ¬ v 5 := u11x1 (d16830 v h) (neg2 b508) (neg2 b378) (neg2 b8) b444 (neg2 b377) b375 b477 (neg2 b20) b18 b476
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b481 : v 481 := u11x4 (d16803 v h) (neg2 b378) b5 b36 b61 b323 b477 (neg2 b20) b18 b509 b476
  have b6 : v 6 := u16x0 (d16801 v h) (neg2 b508) (neg2 b378) b5 (neg2 b8) b346 (neg2 b102) b253 b345 b614 b61 b323 b477 (neg2 b20) b18 b476
  have b275 : ¬ v 275 := u2x1 h.g28.c2455 (neg2 b481)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b576 : v 576 := u8x0 (d16802 v h) b19 b5 b61 b375 b477 b18 b476
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  exact u3x3 h.g35.c3058 (neg2 b576) (neg2 b59) b17

theorem d16892 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b36 : v 36 := u8x0 (d16891 v h) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u9x0 (d16820 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u9x0 (d16838 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b5 : v 5 := u9x0 (d16839 v h) (neg2 b36) b61 b323 b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b508 : ¬ v 508 := u13x0 (d16840 v h) b9 (neg2 b5) b337 b289 b58 (neg2 b62) (neg2 b8) (neg2 b36) b444 (neg2 b20) (neg2 b85) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b243 : v 243 := u12x0 (d16842 v h) (neg2 b208) (neg2 b29) b9 (neg2 b5) b378 b33 (neg2 b36) b444 (neg2 b20) (neg2 b85) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  exact u11x11 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)

theorem d16893 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u7x0 (d16892 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b293 : v 293 := u7x0 (d16890 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b62 : ¬ v 62 := u6x0 (d16804 v h) b36 (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b8 : v 8 := u9x0 (d16844 v h) b36 (neg2 b61) b323 (neg2 b341) (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b35 : v 35 := u8x0 (d15851 v h) b586 b614 b36 b583 (neg2 b61) (neg2 b293) b241
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b5 : v 5 := u18x0 (d16848 v h) (neg2 b8) b298 b346 b297 (neg2 b508) (neg2 b378) b253 b248 b243 b345 b614 (neg2 b61) b323 b477 (neg2 b20) b18 b476
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d16894 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ v 614 ∨ v 508 ∨ ¬ v 8 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b102 : ¬ v 102 := u14x1 (d16880 v h) b5 b614 b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b509 b476
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u18x1 (d16883 v h) b5 b118 b576 (neg2 b35) b123 (neg2 b21) (neg2 b29) b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b476
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16895 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 61 ∨ v 393 ∨ v 394 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b444 : v 444 := u7x1 (d13987 v h) b576 (neg2 b378) b7 b19 b18 (neg2 b69)
  exact u3x3 h.g26.c2301 (neg2 b444) (neg2 b59) b17

theorem d16896 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u7x0 (d16893 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u7x0 (d16892 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b293 : v 293 := u7x0 (d16890 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b508 : ¬ v 508 := u9x0 (d16876 v h) (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b5 : v 5 := u14x0 (d16894 v h) (neg2 b29) b614 b508 (neg2 b8) (neg2 b378) (neg2 b36) (neg2 b61) b375 (neg2 b341) (neg2 b20) b18 b509 b476
  have b35 : ¬ v 35 := u10x0 (d16895 v h) (neg2 b5) (neg2 b378) (neg2 b36) (neg2 b61) b393 b394 (neg2 b20) b18 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b102 : ¬ v 102 := u15x2 (d16881 v h) b35 (neg2 b5) b614 b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b398 b394 (neg2 b20) b18 b509 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d16897 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 62 ∨ ¬ v 293 ∨ v 375 ∨ ¬ v 341 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b543 : v 543 := u6x4 (d10136 v h) b8 (neg2 b293) b546 b544 (neg2 b85)
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b380 : v 380 := u2x1 h.g31.c2703 (neg2 b543)
  have b4 : v 4 := u3x2 h.g31.c2712 (neg2 b543) (neg2 b376)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d16898 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b293 : v 293 := u7x0 (d16890 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u7x0 (d16892 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b36 : v 36 := u7x0 (d16893 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u7x0 (d16896 v h) b323 b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b8 : v 8 := u7x0 (d16897 v h) (neg2 b62) (neg2 b293) b375 (neg2 b341) b138 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u10x0 (d16885 v h) b79 b58 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b20) b138 b476
  have b5 : v 5 := u17x0 (d16887 v h) b367 b355 b319 b307 b81 b79 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b341) (neg2 b20) b18 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : ¬ v 102 := u16x0 (d16889 v h) (neg2 b208) (neg2 b5) b355 b307 b81 b58 b78 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b341) (neg2 b20) b18 (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  exact u6x6 (d16179 v h) b28 (neg2 b94) (neg2 b62) b582 (neg2 b293) b579

theorem d16899 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 378 ∨ ¬ v 323 ∨ ¬ v 341 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b444 : v 444 := u4x3 (d10440 v h) b17 (neg2 b323) b445
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u3x1 (d15334 v h) (neg2 b576) (neg2 b444)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b36 : v 36 := u5x0 (d16345 v h) (neg2 b378) b509 (neg2 b341) b508
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u5x5 (d8224 v h) b35 b193 b172 b192 (neg2 b444)

theorem d16900 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 61 ∨ ¬ v 323 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b422 : v 422 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b335 : ¬ v 335 := u2x1 h.g25.c2217 (neg2 b422)
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b42 : ¬ v 42 := u7x3 (d15322 v h) b477 (neg2 b323) (neg2 b41) (neg2 b329) b475 b476
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  exact u2x2 h.g26.c2341 (neg2 b453) b42

theorem d16901 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 8 ∨ ¬ v 323 ∨ ¬ v 3 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16902 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 6 ∨ v 421 ∨ ¬ v 323 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b422 : ¬ v 422 := u6x0 (d16900 v h) b61 (neg2 b323) b477 b18 b476
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d16903 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 61 ∨ ¬ v 8 ∨ v 421 ∨ ¬ v 378 ∨ ¬ v 323 ∨ v 477 ∨ ¬ v 20 ∨ v 138 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : v 208 := u6x0 (d16901 v h) (neg2 b8) (neg2 b323) (neg2 b3) b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b33 : ¬ v 33 := u6x4 (d15911 v h) (neg2 b508) (neg2 b25) (neg2 b173) (neg2 b61) b476
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b79 : ¬ v 79 := u3x1 h.g19.c1680 (neg2 b325) b17
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b422 : v 422 := u5x3 (d9905 v h) (neg2 b61) (neg2 b377) b6 b421
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b7 : v 7 := u8x2 (d12363 v h) b1 b475 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d16904 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b323 : v 323 := u6x0 (d16898 v h) b477 (neg2 b20) b18 b509 b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b281 : ¬ v 281 := u8x0 (d16899 v h) (neg2 b378) (neg2 b323) (neg2 b341) (neg2 b20) b18 b509 (neg2 b69)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b208 : v 208 := u6x0 (d16901 v h) (neg2 b8) (neg2 b323) (neg2 b3) b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b61 : v 61 := u7x0 (d16902 v h) b6 b421 (neg2 b323) b477 b18 b476
  have b36 : v 36 := u11x0 (d16903 v h) (neg2 b61) (neg2 b8) b421 (neg2 b378) (neg2 b323) b477 (neg2 b20) b138 b509 b476
  have b508 : ¬ v 508 := u9x0 (d16876 v h) (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  exact u4x4 (d10463 v h) (neg2 b323) b33 b509 b508

theorem d16905 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 199 ∨ v 189 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 79 ∨ ¬ v 323 ∨ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b6 : v 6 := u7x1 (d16902 v h) b61 b421 (neg2 b323) b477 b18 b476
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  exact u4x4 h.g5.c454 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d16906 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 8 ∨ ¬ v 61 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b540 : v 540 := u9x1 (d16851 v h) (neg2 b508) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  have b5 : ¬ v 5 := u10x2 (d16871 v h) (neg2 b508) (neg2 b62) b8 (neg2 b36) (neg2 b61) b477 (neg2 b20) b18 b476
  exact u3x3 h.g31.c2681 (neg2 b540) (neg2 b61) b5

theorem d16907 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b323 : v 323 := u6x0 (d16898 v h) b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u6x0 (d16904 v h) b477 (neg2 b20) b18 b509 b476
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b61 : v 61 := u10x0 (d16905 v h) b199 b189 (neg2 b74) (neg2 b76) b79 (neg2 b323) b477 b18 b476
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b36 : v 36 := u6x1 (d16804 v h) (neg2 b62) (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u9x0 (d16906 v h) b8 (neg2 b61) (neg2 b36) (neg2 b62) b477 (neg2 b20) b18 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b102 : ¬ v 102 := u22x0 (d16873 v h) b508 b349 b307 b58 b78 (neg2 b62) b8 (neg2 b36) b348 b342 b294 (neg2 b75) (neg2 b74) (neg2 b73) b306 (neg2 b76) (neg2 b341) (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16908 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b323 : v 323 := u6x0 (d16898 v h) b477 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u6x0 (d16904 v h) b477 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b36 : v 36 := u6x1 (d16804 v h) (neg2 b62) (neg2 b341) (neg2 b137) b509 (neg2 b69)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b61 : v 61 := u10x0 (d16905 v h) b199 b189 (neg2 b74) (neg2 b76) b79 (neg2 b323) b477 b18 b476
  have b8 : v 8 := u6x0 (d16907 v h) b477 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u10x0 (d16885 v h) b79 b58 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b20) b138 b476
  exact u4x4 (d10463 v h) (neg2 b323) b33 b509 b508

theorem d16909 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 378 ∨ v 61 ∨ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b576 : v 576 := u8x2 (d15455 v h) (neg2 b329) (neg2 b93) (neg2 b477) b443 b575 b444 b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b51 : ¬ v 51 := u8x1 (d15804 v h) b323 b389 (neg2 b52) (neg2 b378) (neg2 b377) b393 b59
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b334 : v 334 := u6x1 (d10070 v h) b90 b331 (neg2 b329) b333 b330
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b63 : v 63 := u8x1 (d15644 v h) b43 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59
  exact u3x3 h.g35.c3062 (neg2 b576) (neg2 b63) b21

theorem d16910 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 66 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d16912 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 445 ∨ v 61 ∨ v 323 ∨ ¬ v 477 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b373 : v 373 := u5x4 (d10304 v h) b5 (neg2 b377) b374 b375
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d16913 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ v 397 ∨ v 374 ∨ v 36 ∨ ¬ v 8 ∨ ¬ v 378 ∨ v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b75 : v 75 := u3x0 (d8150 v h) b374 b375
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b379 : ¬ v 379 := u5x1 (d9721 v h) (neg2 b63) b9 b397 b398
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b88 : ¬ v 88 := u11x0 (d6435 v h) (neg2 b102) (neg2 b94) b36 b295 b343 b28 b342 b294 b475 b476
  have b544 : v 544 := u8x4 (d14960 v h) b6 (neg2 b377) b4 b444 (neg2 b85) b18 b60
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d16914 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 413 ∨ ¬ v 378 ∨ v 444 ∨ v 394 ∨ ¬ v 477 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b414 : v 414 := u6x1 (d13723 v h) b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u8x8 (d15455 v h) (neg2 b329) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18

theorem d16915 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : ¬ v 426 := u8x0 (d16909 v h) (neg2 b378) b61 b323 (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b5 : v 5 := u7x0 (d16912 v h) (neg2 b445) b61 b323 (neg2 b477) b18 (neg2 b69)
  have b508 : ¬ v 508 := u12x0 (d16913 v h) (neg2 b5) b397 b374 b36 (neg2 b8) (neg2 b378) b61 b323 (neg2 b20) b18 b476
  have b7 : v 7 := u8x0 (d16914 v h) b413 (neg2 b378) b444 b394 (neg2 b477) b18 (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b544 : v 544 := u8x4 (d14960 v h) b6 (neg2 b377) b4 b444 (neg2 b85) b18 b60
  have b576 : v 576 := u6x3 (d14728 v h) b19 b411 b444 b18 (neg2 b69)
  have b335 : ¬ v 335 := u2x1 h.g25.c2217 (neg2 b422)
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b33 : ¬ v 33 := u8x6 (d15801 v h) b61 b17 (neg2 b34) b450 b454 (neg2 b376) b18
  exact u15x15 (d14684 v h) (neg2 b544) (neg2 b7) b374 b375 (neg2 b34) (neg2 b576) (neg2 b102) b443 b444 b33 (neg2 b20) (neg2 b85) (neg2 b2) b6 (neg2 b173)

theorem d16916 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 378 ∨ v 61 ∨ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : ¬ v 426 := u8x0 (d16909 v h) (neg2 b378) b61 b323 (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b5 : v 5 := u7x0 (d16912 v h) (neg2 b445) b61 b323 (neg2 b477) b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d16917 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 378 ∨ v 61 ∨ v 394 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b576 : v 576 := u6x3 (d14728 v h) b19 b411 b444 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b544 : v 544 := u10x1 (d16829 v h) b6 b414 b373 (neg2 b378) (neg2 b8) b444 (neg2 b377) b18 (neg2 b69)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  exact u2x2 h.g31.c2719 (neg2 b544) (neg2 b78)

theorem d16918 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b426 : ¬ v 426 := u8x0 (d16909 v h) (neg2 b378) b61 b323 (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b8 : v 8 := u5x2 (d9908 v h) b60 (neg2 b378) b426 b425
  have b36 : v 36 := u8x0 (d16915 v h) (neg2 b378) b61 b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u9x0 (d16916 v h) (neg2 b36) (neg2 b378) b61 b323 (neg2 b477) (neg2 b20) b18 b476
  have b445 : v 445 := u12x0 (d16917 v h) b508 (neg2 b36) (neg2 b8) (neg2 b378) b61 b394 (neg2 b477) (neg2 b20) b18 b509 (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b5 : v 5 := u7x0 (d16912 v h) (neg2 b445) b61 b323 (neg2 b477) b18 (neg2 b69)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b7 : v 7 := u8x0 (d16914 v h) b413 (neg2 b378) b444 b394 (neg2 b477) b18 (neg2 b69)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g25.c2216 (neg2 b422) b329

theorem d16919 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 62 ∨ v 61 ∨ v 323 ∨ ¬ v 477 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : v 5 := u7x0 (d16912 v h) (neg2 b445) b61 b323 (neg2 b477) b18 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b8 : v 8 := u11x8 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b475 (neg2 b85)
  have b7 : v 7 := u9x1 (d14769 v h) (neg2 b62) b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b582 : v 582 := u6x3 (d16179 v h) b28 (neg2 b94) (neg2 b62) (neg2 b293) b579
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  exact u3x3 h.g35.c3116 (neg2 b582) (neg2 b329) b26

theorem d16920 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 413 ∨ v 61 ∨ v 323 ∨ ¬ v 477 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b445 : ¬ v 445 := u7x1 (d16912 v h) b5 b61 b323 (neg2 b477) b18 (neg2 b69)
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d16921 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 378 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u11x9 (d13829 v h) b378 (neg2 b94) b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b69)
  exact u8x8 (d14960 v h) b6 (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60

theorem d16922 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 159 ∨ v 508 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 295 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 78 ∨ v 61 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b454 : v 454 := u5x4 (d9928 v h) b61 (neg2 b376) b453 b18
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  exact u2x2 h.g26.c2342 (neg2 b454) b335

theorem d16923 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 36 ∨ v 378 ∨ v 61 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b508 : ¬ v 508 := u11x0 (d16921 v h) (neg2 b5) b8 (neg2 b36) b378 b444 (neg2 b377) (neg2 b477) (neg2 b20) b18 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : v 208 := u17x0 (d16922 v h) b159 b508 (neg2 b5) b8 (neg2 b36) b295 b294 (neg2 b75) (neg2 b73) b78 b61 (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b33 : v 33 := u13x7 (d14651 v h) (neg2 b208) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b6 : v 6 := u8x0 (d14960 v h) (neg2 b377) b4 b444 b544 (neg2 b85) b18 b60
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u11x11 (d13829 v h) b378 (neg2 b94) b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d16924 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u7x0 (d16918 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u7x0 (d16919 v h) (neg2 b62) b61 b323 (neg2 b477) b18 b476
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b5 : v 5 := u7x0 (d16920 v h) b413 b61 b323 (neg2 b477) b18 (neg2 b69)
  have b102 : ¬ v 102 := u10x0 (d16923 v h) (neg2 b5) b8 (neg2 b36) b378 b61 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b99 : ¬ v 99 := u12x0 (d13917 v h) b297 b345 b343 b342 b295 b294 b7 b475 b8 b476 (neg2 b84)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  exact u14x14 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148

theorem d16925 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u7x0 (d16918 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u7x0 (d16919 v h) (neg2 b62) b61 b323 (neg2 b477) b18 b476
  have b8 : v 8 := u7x0 (d16924 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b445 : ¬ v 445 := u7x1 (d16912 v h) b5 b61 b323 (neg2 b477) b18 (neg2 b69)
  have b413 : v 413 := u7x1 (d16920 v h) b5 b61 b323 (neg2 b477) b18 (neg2 b69)
  have b508 : ¬ v 508 := u7x2 (d15449 v h) (neg2 b173) b445 (neg2 b477) b443 b444 b476
  have b208 : ¬ v 208 := u6x4 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b173)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b9 : v 9 := u10x2 (d16841 v h) b208 (neg2 b347) b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d16926 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 124 ∨ ¬ v 208 ∨ v 33 ∨ ¬ v 36 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  exact u9x9 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)

theorem d16927 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 287 ∨ ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 289 ∨ v 288 ∨ v 81 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : v 292 := u7x2 (d10025 v h) b6 (neg2 b85) b291 b289 b288 (neg2 b287)
  exact u4x4 (d11424 v h) b35 (neg2 b292) (neg2 b173) b81

theorem d16928 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b378 : ¬ v 378 := u7x0 (d16918 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b36 : v 36 := u7x0 (d16919 v h) (neg2 b62) b61 b323 (neg2 b477) b18 b476
  have b8 : v 8 := u7x0 (d16924 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b5 : v 5 := u7x0 (d16925 v h) b61 b323 (neg2 b20) b18 b509 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b508 : ¬ v 508 := u13x0 (d16840 v h) b9 (neg2 b5) b337 b289 b58 (neg2 b62) (neg2 b8) (neg2 b36) b444 (neg2 b20) (neg2 b85) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b7 : ¬ v 7 := u11x0 (d16927 v h) (neg2 b287) (neg2 b5) (neg2 b8) (neg2 b36) b289 b288 b81 (neg2 b20) (neg2 b85) (neg2 b173)
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b124 : v 124 := u9x1 (d16926 v h) b7 (neg2 b208) b33 (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  exact u2x2 h.g8.c695 (neg2 b124) b98

theorem d16929 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 5 ∨ ¬ v 378 ∨ v 36 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b341 : ¬ v 341 := u9x4 (d16844 v h) b8 b36 (neg2 b61) b323 (neg2 b20) b18 b509 b476
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b374 : v 374 := u4x1 (d10296 v h) (neg2 b82) b375 b373
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b444 : v 444 := u5x4 (d10344 v h) (neg2 b329) b18 b445 b443
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b47 : ¬ v 47 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b43)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  exact u5x5 (d9969 v h) (neg2 b65) (neg2 b381) b502 b31 b501

theorem d16930 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 100 ∨ ¬ v 35 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  exact u7x7 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288 (neg2 b287)

theorem d16931 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 8 ∨ v 5 ∨ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 138 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b7 : v 7 := u8x0 (d12839 v h) b375 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b287 : ¬ v 287 := u12x0 (d16930 v h) b100 (neg2 b35) (neg2 b8) (neg2 b7) b5 (neg2 b27) (neg2 b61) b375 (neg2 b20) (neg2 b3) (neg2 b69)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : v 444 := u7x5 (d15449 v h) (neg2 b173) b445 (neg2 b508) (neg2 b477) b443 b476
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u11x11 (d14489 v h) (neg2 b508) b5 b1 (neg2 b21) b476 (neg2 b61) b33 (neg2 b20) b25 b138 (neg2 b69)

theorem d16932 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 347 ∨ v 539 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 5 ∨ v 95 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 20 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u7x7 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575 (neg2 b61)

theorem d16933 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 79 ∨ v 508 ∨ v 4 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 5 ∨ v 507 ∨ v 95 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b100 : v 100 := u10x6 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b182 b6 b177
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b81 : v 81 := u11x3 (d16846 v h) (neg2 b100) (neg2 b7) (neg2 b8) b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d16934 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 378 ∨ v 36 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b7 : v 7 := u8x0 (d12839 v h) b375 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b8 : v 8 := u9x0 (d16929 v h) b5 (neg2 b378) b36 b323 (neg2 b20) b18 b509 b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b508 : ¬ v 508 := u10x0 (d16931 v h) (neg2 b8) b5 b36 (neg2 b61) b375 (neg2 b477) (neg2 b20) b138 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b287 : ¬ v 287 := u12x0 (d16932 v h) (neg2 b347) b539 (neg2 b8) (neg2 b7) b5 b95 (neg2 b61) b375 (neg2 b20) b252 (neg2 b69)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : v 444 := u6x2 (d10351 v h) b445 b443 (neg2 b477) (neg2 b208) (neg2 b173)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b6 : v 6 := u13x0 (d16933 v h) b79 b508 b4 (neg2 b8) (neg2 b7) b5 b507 b95 (neg2 b61) (neg2 b20) (neg2 b137) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d16935 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 329 ∨ v 78 ∨ v 92 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 27 ∨ v 36 ∨ ¬ v 61 ∨ ¬ v 293 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b154 : v 154 := u9x2 (d14405 v h) b78 b159 b34 (neg2 b35) b26 (neg2 b27) (neg2 b61) b92
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  exact u3x3 h.g29.c2559 (neg2 b508) (neg2 b66) b40

theorem d16936 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 413 ∨ ¬ v 5 ∨ ¬ v 378 ∨ v 36 ∨ ¬ v 61 ∨ ¬ v 293 ∨ v 138 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b508 : ¬ v 508 := u11x0 (d16935 v h) (neg2 b329) b78 b92 (neg2 b5) (neg2 b102) (neg2 b27) b36 (neg2 b61) (neg2 b293) (neg2 b2)
  have b35 : ¬ v 35 := u18x0 (d14532 v h) b78 b297 b345 b36 (neg2 b27) (neg2 b5) b159 b508 b476 (neg2 b61) b507 b8 b475 (neg2 b85) (neg2 b2) b92 b60
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  exact u5x5 (d10276 v h) b36 (neg2 b293) b614 b612 (neg2 b102)

theorem d16937 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 8 ∨ ¬ v 5 ∨ v 36 ∨ ¬ v 61 ∨ v 375 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b7 : v 7 := u8x0 (d12839 v h) b375 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d16938 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 413 ∨ ¬ v 378 ∨ v 394 ∨ ¬ v 477 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b444 : v 444 := u8x3 (d16914 v h) b7 b413 (neg2 b378) b394 (neg2 b477) b18 (neg2 b69)
  exact u3x3 h.g26.c2301 (neg2 b444) (neg2 b59) b17

theorem d16939 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 543 ∨ v 544 ∨ v 576 ∨ v 6 ∨ v 19 ∨ ¬ v 347 ∨ v 508 ∨ ¬ v 8 ∨ v 507 ∨ ¬ v 208 ∨ ¬ v 477 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  exact u3x3 h.g31.c2740 (neg2 b546) (neg2 b347) b10

theorem d16940 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 373 ∨ v 543 ∨ v 544 ∨ v 96 ∨ v 508 ∨ v 114 ∨ v 413 ∨ v 583 ∨ v 507 ∨ v 36 ∨ ¬ v 61 ∨ ¬ v 293 ∨ ¬ v 137 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b37 : v 37 := u8x0 (d15898 v h) b35 (neg2 b347) b36 b583 (neg2 b61) (neg2 b293) b241
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b310 : v 310 := u5x1 (d10042 v h) b96 (neg2 b305) b307 b306
  have b88 : ¬ v 88 := u7x1 (d10034 v h) b36 b298 b295 (neg2 b293) b297 b294
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u3x2 h.g17.c1557 (neg2 b310) (neg2 b102)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  exact u4x4 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38) (neg2 b40)

theorem d16941 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 36 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b5 : v 5 := u8x0 (d16934 v h) (neg2 b378) b36 b323 (neg2 b20) b18 b509 b476
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b8 : v 8 := u10x0 (d16936 v h) b413 (neg2 b5) (neg2 b378) b36 (neg2 b61) (neg2 b293) b138 b509 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b508 : ¬ v 508 := u10x0 (d16937 v h) (neg2 b8) (neg2 b5) b36 (neg2 b61) b375 (neg2 b293) (neg2 b20) b138 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b7 : v 7 := u7x0 (d16938 v h) b413 (neg2 b378) b394 (neg2 b477) b18 (neg2 b69)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b96 : ¬ v 96 := u5x0 (d4828 v h) (neg2 b208) (neg2 b5) (neg2 b173) (neg2 b7)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b444 : v 444 := u15x0 (d16939 v h) b543 b544 b576 b6 b19 (neg2 b347) b508 (neg2 b8) b507 (neg2 b208) (neg2 b477) (neg2 b20) (neg2 b85) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b35 : v 35 := u16x0 (d16940 v h) b373 b543 b544 b96 b508 b114 b413 b583 b507 b36 (neg2 b61) (neg2 b293) (neg2 b137) b509 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b154 : v 154 := u9x2 (d14405 v h) b78 b159 b34 (neg2 b35) b26 (neg2 b27) (neg2 b61) b92
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d16942 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 100 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 79 ∨ ¬ v 61 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d16943 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b378 : ¬ v 378 := u7x0 (d16941 v h) b36 b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b8 : v 8 := u11x8 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b475 (neg2 b85)
  have b7 : v 7 := u9x1 (d14769 v h) (neg2 b62) b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b5 : v 5 := u10x0 (d16942 v h) (neg2 b42) (neg2 b41) b100 (neg2 b7) (neg2 b8) b79 (neg2 b61) b138 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b582 : v 582 := u6x3 (d16179 v h) b28 (neg2 b94) (neg2 b62) (neg2 b293) b579
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  exact u4x4 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27) (neg2 b32)

theorem d16944 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 5 ∨ ¬ v 378 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b7 : v 7 := u7x0 (d16938 v h) b413 (neg2 b378) b394 (neg2 b477) b18 (neg2 b69)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b507 : ¬ v 507 := u5x0 (d5714 v h) (neg2 b378) (neg2 b376) (neg2 b7) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u8x6 (d11247 v h) (neg2 b329) b19 b443 b575 (neg2 b93) b576 b18
  have b331 : v 331 := u6x2 (d10070 v h) b90 b334 (neg2 b329) b333 b330
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b377 : ¬ v 377 := u5x1 (d9716 v h) b59 b390 b5 b389
  exact u2x2 h.g26.c2282 b377 (neg2 b83)

theorem d16945 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 373 ∨ ¬ v 378 ∨ v 375 ∨ ¬ v 293 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d16946 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 414 ∨ v 243 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b10 : v 10 := u7x4 (d8264 v h) b18 b414 b243 b147 b413 b12
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u5x5 (d10004 v h) (neg2 b98) b9 b243 b242 b241

theorem d16947 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 123 ∨ v 373 ∨ v 540 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u12x0 (d16946 v h) b414 b243 (neg2 b7) (neg2 b8) b123 (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b283 : v 283 := u7x4 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b282 b285
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  exact u2x2 h.g29.c2533 b379 (neg2 b82)

theorem d16948 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 208 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 5 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b10 : v 10 := u10x4 (d14437 v h) b243 b4 b34 (neg2 b36) b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b79 : v 79 := u10x0 (d14777 v h) (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u2x2 h.g24.c2161 (neg2 b411) (neg2 b79)

theorem d16949 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 5 ∨ ¬ v 378 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b7 : v 7 := u5x0 (d16945 v h) b373 (neg2 b378) b375 (neg2 b293)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u8x0 (d16944 v h) b5 (neg2 b378) b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b208 : v 208 := u11x0 (d16947 v h) (neg2 b7) (neg2 b8) b123 b373 b540 b323 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u10x0 (d16948 v h) (neg2 b208) (neg2 b7) (neg2 b8) b5 (neg2 b36) (neg2 b61) (neg2 b20) b18 b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b281 : ¬ v 281 := u12x1 (d16853 v h) b444 (neg2 b378) b508 b373 b540 (neg2 b36) (neg2 b61) (neg2 b20) b18 b509 b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b243 : v 243 := u12x2 (d16946 v h) b413 b414 (neg2 b7) (neg2 b8) b123 (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d16950 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 444 ∨ v 414 ∨ ¬ v 347 ∨ v 508 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 123 ∨ v 373 ∨ v 540 ∨ ¬ v 36 ∨ v 282 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 375 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b413 : v 413 := u12x0 (d16946 v h) b414 b243 (neg2 b7) (neg2 b8) b123 (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b283 : v 283 := u7x4 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b282 b285
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b374 : v 374 := u4x1 (d10296 v h) (neg2 b82) b375 b373
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b614 : v 614 := u9x3 (d15381 v h) (neg2 b93) b578 b21 (neg2 b281) (neg2 b275) (neg2 b444) b33 b18
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d16951 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 378 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b8 : v 8 := u8x0 (d16944 v h) b5 (neg2 b378) b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b7 : v 7 := u5x0 (d16945 v h) b373 (neg2 b378) b375 (neg2 b293)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b208 : v 208 := u11x0 (d16947 v h) (neg2 b7) (neg2 b8) b123 b373 b540 b323 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b508 : ¬ v 508 := u10x0 (d16948 v h) (neg2 b208) (neg2 b7) (neg2 b8) b5 (neg2 b36) (neg2 b61) (neg2 b20) b18 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b444 : v 444 := u8x0 (d16949 v h) b5 (neg2 b378) b323 (neg2 b20) b18 b509 b476
  have b243 : v 243 := u18x0 (d16950 v h) (neg2 b444) b414 (neg2 b347) b508 (neg2 b7) (neg2 b8) b123 b373 b540 (neg2 b36) b282 (neg2 b75) (neg2 b73) b375 (neg2 b20) b18 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b58 : ¬ v 58 := u11x0 (d14493 v h) b508 b540 b373 b1 (neg2 b21) b476 b33 (neg2 b20) b475 (neg2 b84)
  have b98 : v 98 := u15x0 (d13431 v h) b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b352 : ¬ v 352 := u3x0 h.g21.c1879 (neg2 b98) b9
  have b304 : ¬ v 304 := u3x0 h.g17.c1507 (neg2 b98) b9
  exact u9x9 (d14881 v h) (neg2 b63) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)

theorem d16952 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 394 ∨ ¬ v 477 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b7 : v 7 := u7x0 (d16938 v h) b413 (neg2 b378) b394 (neg2 b477) b18 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d5714 v h) (neg2 b378) (neg2 b376) (neg2 b7) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d16953 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b5 : v 5 := u7x0 (d16951 v h) (neg2 b378) b323 (neg2 b20) b18 b509 b476
  have b35 : ¬ v 35 := u10x0 (d16895 v h) (neg2 b5) (neg2 b378) (neg2 b36) (neg2 b61) b393 b394 (neg2 b20) b18 (neg2 b69)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b8 : v 8 := u9x0 (d16952 v h) b508 (neg2 b378) (neg2 b36) b394 (neg2 b477) b18 b509 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b614 : v 614 := u15x3 (d16881 v h) b35 (neg2 b5) (neg2 b102) b508 (neg2 b378) (neg2 b8) (neg2 b36) (neg2 b61) b398 b394 (neg2 b20) b18 b509 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g2.c243 (neg2 b8) (neg2 b36) (neg2 b37)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b27 : v 27 := u6x1 (d6855 v h) b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b382 : v 382 := u2x0 h.g37.c3252 (neg2 b81)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d16954 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 7 ∨ v 8 ∨ v 5 ∨ v 361 ∨ v 313 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b38 : ¬ v 38 := u16x2 (d13990 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b7 b18 b8 b476 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b33 : v 33 := u15x9 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b25 : ¬ v 25 := u6x1 (d15911 v h) (neg2 b508) (neg2 b173) (neg2 b61) (neg2 b33) b476
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b39 : v 39 := u10x0 (d14176 v h) b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u10x10 (d6137 v h) (neg2 b293) (neg2 b84) b540 b28 b579 b13 (neg2 b94) b539 b580 b7

theorem d16955 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ v 158 ∨ v 7 ∨ v 8 ∨ v 123 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ ¬ v 36 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b33 : v 33 := u9x7 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b353 : ¬ v 353 := u5x1 (d10120 v h) b38 b509 b508 b507
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d16956 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ v 5 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b508 : ¬ v 508 := u15x0 (d16954 v h) b7 b8 b5 b361 b313 b58 b78 (neg2 b62) (neg2 b36) (neg2 b61) (neg2 b293) (neg2 b20) b18 b476
  have b208 : v 208 := u17x0 (d16955 v h) b508 b158 b7 b8 b123 b58 b78 (neg2 b62) (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b33 : v 33 := u15x9 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b507 : v 507 := u5x4 (d10120 v h) b38 (neg2 b353) b509 b508
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b243 : ¬ v 243 := u5x2 (d10495 v h) b476 b475 (neg2 b208) (neg2 b507)
  have b380 : ¬ v 380 := u3x1 h.g29.c2548 (neg2 b507) b38
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b321 : v 321 := u5x4 (d10056 v h) b89 (neg2 b317) b318 b319
  have b56 : ¬ v 56 := u4x3 h.g5.c494 (neg2 b27) (neg2 b32) (neg2 b51)
  exact u3x3 h.g18.c1642 (neg2 b321) (neg2 b97) b56

theorem d16957 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 34 ∨ v 8 ∨ v 343 ∨ v 295 ∨ v 78 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d16958 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 34 ∨ v 8 ∨ v 295 ∨ v 78 ∨ ¬ v 36 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b92 : ¬ v 92 := u3x1 h.g16.c1456 (neg2 b297) b8
  have b158 : v 158 := u11x7 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) (neg2 b20) b18 b148
  exact u2x2 h.g9.c830 (neg2 b158) b92

theorem d16959 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 5 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b7 : v 7 := u8x0 (d16956 v h) b8 b5 b323 (neg2 b20) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b208 : v 208 := u13x0 (d16958 v h) b34 b8 b295 b78 (neg2 b36) b294 (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d16960 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 33 ∨ v 123 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  exact u9x9 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)

theorem d16961 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 98 ∨ v 373 ∨ v 294 ∨ v 375 ∨ ¬ v 293 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  have b297 : v 297 := u8x5 (d12839 v h) b7 b375 (neg2 b293) b373 b298 b294 (neg2 b84)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x1 (d12486 v h) (neg2 b297) (neg2 b173) (neg2 b208)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d16962 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 414 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 123 ∨ v 283 ∨ ¬ v 36 ∨ v 282 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b413 : v 413 := u12x0 (d16946 v h) b414 b243 (neg2 b7) (neg2 b8) b123 (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u7x7 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b283 b282 b285

theorem d16963 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b8 : v 8 := u7x0 (d16959 v h) b5 b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u10x0 (d16885 v h) b79 b58 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b20) b138 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b98 : v 98 := u8x0 (d16960 v h) b33 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b7 : v 7 := u7x0 (d16961 v h) (neg2 b98) b373 b294 b375 (neg2 b293) (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b243 : v 243 := u13x0 (d16962 v h) b414 (neg2 b7) (neg2 b8) b123 b283 (neg2 b36) b282 (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  exact u6x6 (d10137 v h) b14 (neg2 b311) b546 b544 b543 (neg2 b85)

theorem d16964 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 7 ∨ v 8 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b123 : v 123 := u17x5 (d16955 v h) b208 b508 b158 b7 b8 b58 b78 (neg2 b62) (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b297 : v 297 := u7x5 (d10032 v h) b8 (neg2 b85) b298 b295 (neg2 b293) b294
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  exact u3x3 h.g16.c1455 (neg2 b297) (neg2 b91) b7

theorem d16965 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u6x0 (d16963 v h) b323 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b98 : ¬ v 98 := u7x1 (d16961 v h) b7 b373 b294 b375 (neg2 b293) (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b208 : v 208 := u8x0 (d16964 v h) b7 b8 b323 (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b33 : v 33 := u9x3 (d16926 v h) b7 b124 (neg2 b208) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b582 : v 582 := u6x3 (d16179 v h) b28 (neg2 b94) (neg2 b62) (neg2 b293) b579
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b13 : v 13 := u10x5 (d6137 v h) (neg2 b293) (neg2 b84) b540 b28 b579 (neg2 b94) b539 b580 b7
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  exact u3x3 h.g22.c1975 (neg2 b364) (neg2 b102) b39

theorem d16966 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u6x0 (d16963 v h) b323 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b7 : v 7 := u7x0 (d16965 v h) b8 b323 (neg2 b20) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b208 : v 208 := u13x0 (d16958 v h) b34 b8 b295 b78 (neg2 b36) b294 (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d16967 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 208 ∨ v 33 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 36 ∨ v 294 ∨ v 375 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b98 : ¬ v 98 := u7x1 (d16961 v h) b7 b373 b294 b375 (neg2 b293) (neg2 b69)
  have b124 : v 124 := u9x1 (d16926 v h) b7 (neg2 b208) b33 (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  exact u2x2 h.g8.c695 (neg2 b124) b98

theorem d16968 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b61 : v 61 := u6x0 (d16928 v h) b323 (neg2 b20) b18 b509 b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b36 : v 36 := u6x0 (d16943 v h) b323 (neg2 b20) b18 b509 b476
  have b378 : ¬ v 378 := u6x0 (d16953 v h) b323 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b5 : v 5 := u6x0 (d16963 v h) b323 (neg2 b20) b18 b509 b476
  have b8 : v 8 := u6x0 (d16966 v h) b323 (neg2 b20) b18 b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b508 : ¬ v 508 := u10x0 (d16885 v h) b79 b58 (neg2 b62) (neg2 b8) (neg2 b36) (neg2 b61) (neg2 b20) b138 b476
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b208 : v 208 := u10x0 (d16841 v h) (neg2 b347) b9 b349 b58 (neg2 b62) b33 (neg2 b36) (neg2 b20) (neg2 b69)
  have b7 : v 7 := u11x0 (d16967 v h) (neg2 b208) b33 b58 (neg2 b62) (neg2 b36) b294 b375 (neg2 b293) (neg2 b20) b476
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b10 : v 10 := u9x6 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b9 (neg2 b8)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b444 : v 444 := u15x0 (d16939 v h) b543 b544 b576 b6 b19 (neg2 b347) b508 (neg2 b8) b507 (neg2 b208) (neg2 b477) (neg2 b20) (neg2 b85) (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  exact u11x11 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)

theorem d16969 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 7 ∨ v 5 ∨ v 8 ∨ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b540 : v 540 := u8x3 (d15115 v h) b5 b1 b389 (neg2 b377) b59 b444 (neg2 b69)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  have b23 : v 23 := u5x2 (d9944 v h) b61 (neg2 b381) b470 b469
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b12 : ¬ v 12 := u4x0 h.g2.c194 (neg2 b14) (neg2 b22) (neg2 b23)
  exact u5x5 (d9917 v h) (neg2 b64) (neg2 b380) b12 b434 b433

theorem d16970 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 5 ∨ v 8 ∨ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b61 : v 61 := u10x0 (d16969 v h) b7 b5 b8 b36 (neg2 b323) (neg2 b477) (neg2 b20) b18 b476
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d16971 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 7 ∨ v 5 ∨ v 454 ∨ v 8 ∨ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b540 : v 540 := u8x3 (d15115 v h) b5 b1 b389 (neg2 b377) b59 b444 (neg2 b69)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  exact u5x5 (d9944 v h) b61 (neg2 b381) b23 b470 b469

theorem d16972 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 508 ∨ ¬ v 323 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  exact u3x3 (d15334 v h) (neg2 b576) (neg2 b508) (neg2 b444)

theorem d16973 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 377 ∨ ¬ v 379 ∨ ¬ v 61 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 426 ∨ ¬ v 323 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b275 : ¬ v 275 := u4x0 (d16972 v h) (neg2 b508) (neg2 b323) (neg2 b69)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b51) (neg2 b52)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u8x6 (d11247 v h) (neg2 b329) b19 b443 b575 (neg2 b93) b576 b18
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d16974 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 8 ∨ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b7 : v 7 := u9x0 (d16970 v h) b5 b8 b36 (neg2 b323) (neg2 b477) (neg2 b20) b18 b476
  have b61 : v 61 := u11x0 (d16971 v h) (neg2 b7) b5 b454 b8 b36 (neg2 b323) (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b508 : ¬ v 508 := u11x0 (d16973 v h) (neg2 b377) (neg2 b379) (neg2 b61) (neg2 b7) b5 (neg2 b426) (neg2 b323) (neg2 b20) b18 (neg2 b69)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d16975 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b5 : v 5 := u7x0 (d16974 v h) b8 b36 (neg2 b20) b18 b509 b476
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b61 : ¬ v 61 := u10x5 (d16936 v h) b8 b413 (neg2 b5) (neg2 b378) b36 (neg2 b293) b138 b509 b476
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b31 : v 31 := u5x3 (d9968 v h) b62 (neg2 b381) b502 b501
  have b402 : ¬ v 402 := u2x0 h.g24.c2125 b54
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b7 : v 7 := u7x2 (d13608 v h) b13 (neg2 b65) b62 b1 b475 (neg2 b84)
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d16976 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 62 ∨ v 7 ∨ v 5 ∨ ¬ v 8 ∨ v 298 ∨ v 297 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b6 : ¬ v 6 := u4x0 h.g3.c294 (neg2 b8) (neg2 b51) (neg2 b52)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b543 : ¬ v 543 := u2x0 h.g31.c2709 (neg2 b82)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b544 : v 544 := u12x1 (d12993 v h) b443 b4 b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  exact u5x5 (d9945 v h) (neg2 b65) (neg2 b381) b23 b470 b469

theorem d16977 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 5 ∨ ¬ v 8 ∨ v 298 ∨ v 346 ∨ v 297 ∨ v 345 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b61 : v 61 := u12x0 (d16976 v h) b62 b7 b5 (neg2 b8) b298 b297 (neg2 b323) (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d16978 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b598 : ¬ v 598 := u3x0 h.g37.c3289 (neg2 b323) b1
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b540 : v 540 := u7x5 (d12609 v h) (neg2 b323) b444 b1 b5 b17 (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b77 : v 77 := u2x0 h.g18.c1658 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b411 : ¬ v 411 := u4x3 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b596 : ¬ v 596 := u3x0 h.g37.c3278 (neg2 b64) b11
  have b6 : v 6 := u8x6 (d14573 v h) b4 b411 b18 b544 b444 (neg2 b85) b60
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b98 : ¬ v 98 := u6x2 (d10244 v h) b5 (neg2 b287) b595 b596 b598
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b30 : v 30 := u3x2 h.g28.c2439 (neg2 b477) (neg2 b305)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b54 : ¬ v 54 := u4x3 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b51)
  exact u2x2 h.g8.c719 (neg2 b132) b54

theorem d16979 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 61 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 8 ∨ v 36 ∨ ¬ v 323 ∨ ¬ v 293 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b444 : v 444 := u7x1 (d12609 v h) (neg2 b323) b1 b5 b17 b540 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d16980 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ ¬ v 61 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 8 ∨ v 36 ∨ ¬ v 323 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 138 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b508 : ¬ v 508 := u11x0 (d16979 v h) (neg2 b61) (neg2 b7) b5 (neg2 b8) b36 (neg2 b323) (neg2 b293) (neg2 b20) (neg2 b85) (neg2 b69)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b444 : v 444 := u7x1 (d12609 v h) (neg2 b323) b1 b5 b17 b540 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b6 : v 6 := u13x0 (d16933 v h) b79 b508 b4 (neg2 b8) (neg2 b7) b5 b507 b95 (neg2 b61) (neg2 b20) (neg2 b137) (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  exact u9x9 (d11155 v h) (neg2 b65) (neg2 b311) b546 b4 b14 (neg2 b2) (neg2 b85) (neg2 b444) (neg2 b13)

theorem d16981 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u6x0 (d16975 v h) b36 (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b7 : v 7 := u12x0 (d16977 v h) b5 (neg2 b8) b298 b346 b297 b345 (neg2 b323) (neg2 b477) (neg2 b20) b18 b476
  have b61 : v 61 := u10x0 (d16978 v h) (neg2 b7) b5 (neg2 b8) (neg2 b27) (neg2 b323) (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b508 : ¬ v 508 := u11x0 (d16979 v h) (neg2 b61) (neg2 b7) b5 (neg2 b8) b36 (neg2 b323) (neg2 b293) (neg2 b20) (neg2 b85) (neg2 b69)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b507 : v 507 := u12x0 (d16980 v h) (neg2 b61) (neg2 b7) b5 (neg2 b8) b36 (neg2 b323) (neg2 b293) (neg2 b20) b138 b509 (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  exact u6x6 (d10028 v h) b89 b298 b295 (neg2 b293) b297 b294

theorem d16982 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 42 ∨ v 507 ∨ ¬ v 378 ∨ v 7 ∨ v 9 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 2 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : ¬ v 63 := u8x1 (d13926 v h) b9 b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d16983 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u6x0 (d16975 v h) b36 (neg2 b20) b18 b509 b476
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b5 : v 5 := u6x0 (d16981 v h) b36 (neg2 b20) b18 b509 b476
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b394 : v 394 := u7x3 (d16938 v h) b7 b413 (neg2 b378) (neg2 b477) b18 (neg2 b69)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b49 : ¬ v 49 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b52)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b61 : v 61 := u11x0 (d16982 v h) (neg2 b42) b507 (neg2 b378) b7 b9 (neg2 b323) (neg2 b477) (neg2 b2) b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52) (neg2 b54)

theorem d16984 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 6 ∨ v 19 ∨ v 4 ∨ v 421 ∨ ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b544 : v 544 := u8x4 (d14960 v h) b6 (neg2 b377) b4 b444 (neg2 b85) b18 b60
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b335 : ¬ v 335 := u2x1 h.g25.c2217 (neg2 b422)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b76 : v 76 := u2x0 h.g14.c1286 (neg2 b65)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b604 : ¬ v 604 := u3x0 h.g38.c3361 (neg2 b65) b23
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d16985 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b8 : v 8 := u6x0 (d16975 v h) b36 (neg2 b20) b18 b509 b476
  have b5 : v 5 := u6x0 (d16981 v h) b36 (neg2 b20) b18 b509 b476
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b7 : v 7 := u6x0 (d16983 v h) b36 (neg2 b20) b18 b509 b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b61 : v 61 := u12x0 (d16984 v h) b6 b19 b4 b421 (neg2 b5) (neg2 b8) (neg2 b323) (neg2 b477) (neg2 b20) b18 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b444 : v 444 := u7x6 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b576
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b540 : v 540 := u6x3 (d10131 v h) b13 (neg2 b311) b542 b539 (neg2 b84)
  have b65 : ¬ v 65 := u3x1 h.g31.c2684 (neg2 b540) b13
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b375 : v 375 := u5x3 (d10302 v h) b13 (neg2 b381) b374 b373
  have b582 : v 582 := u6x2 (d10208 v h) b28 (neg2 b293) b579 (neg2 b94) b580
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d16986 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 5 ∨ v 7 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b540 : v 540 := u8x3 (d15115 v h) b5 b1 b389 (neg2 b377) b59 b444 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b62 : ¬ v 62 := u3x1 h.g31.c2682 (neg2 b540) b7
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b508 : ¬ v 508 := u3x0 h.g29.c2557 (neg2 b64) b38
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b35 : ¬ v 35 := u4x0 h.g6.c546 (neg2 b36) (neg2 b51) (neg2 b52)
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d16987 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 373 ∨ v 540 ∨ v 7 ∨ v 413 ∨ ¬ v 293 ∨ ¬ v 137 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b414 : v 414 := u6x1 (d13723 v h) b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d16988 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b61 : v 61 := u11x0 (d16986 v h) b5 b7 b8 (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) b18 b509 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b378 : ¬ v 378 := u8x0 (d16987 v h) b373 b540 b7 b413 (neg2 b293) (neg2 b137) b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b508 : ¬ v 508 := u15x0 (d16954 v h) b7 b8 b5 b361 b313 b58 b78 (neg2 b62) (neg2 b36) (neg2 b61) (neg2 b293) (neg2 b20) b18 b476
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b208 : v 208 := u17x0 (d16955 v h) b508 b158 b7 b8 b123 b58 b78 (neg2 b62) (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : v 298 := u7x2 (d10032 v h) b8 (neg2 b85) b295 (neg2 b293) b297 b294
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b52 : v 52 := u3x2 h.g17.c1467 (neg2 b298) (neg2 b104)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52) (neg2 b54)

theorem d16989 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 61 ∨ v 7 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2557 (neg2 b64) b38
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d16990 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 7 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u7x0 (d16988 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b378 : ¬ v 378 := u8x0 (d16989 v h) b61 b7 b8 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b102 : ¬ v 102 := u10x0 (d16923 v h) (neg2 b5) b8 (neg2 b36) b378 b61 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u11x0 (d16921 v h) (neg2 b5) b8 (neg2 b36) b378 b444 (neg2 b377) (neg2 b477) (neg2 b20) b18 b476
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  have b99 : v 99 := u13x1 (d14602 v h) (neg2 b243) (neg2 b94) b26 (neg2 b5) b1 (neg2 b62) (neg2 b21) b18 b476 b475 b153 (neg2 b69)
  exact u11x11 (d14032 v h) (neg2 b99) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476

theorem d16991 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 329 ∨ ¬ v 61 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b444 : v 444 := u7x6 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b576
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d16992 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ ¬ v 329 ∨ v 341 ∨ ¬ v 414 ∨ ¬ v 378 ∨ ¬ v 61 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 293 ∨ v 138 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b26 : v 26 := u7x1 (d16192 v h) b62 b25 (neg2 b34) (neg2 b33) b341 (neg2 b376)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d16993 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 619 ∨ ¬ v 52 ∨ ¬ v 61 ∨ ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b377 : ¬ v 377 := u10x5 (d15811 v h) (neg2 b61) (neg2 b287) b550 b578 (neg2 b52) (neg2 b36) (neg2 b20) b547 b575
  have b51 : ¬ v 51 := u4x2 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b52)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b104 : ¬ v 104 := u5x2 (d8959 v h) b51 b619 (neg2 b61) (neg2 b287)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u7x7 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324 b325

theorem d16994 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u7x0 (d16990 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b5 : v 5 := u7x0 (d16988 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u6x1 (d13723 v h) b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b508 : ¬ v 508 := u10x0 (d16991 v h) (neg2 b329) (neg2 b61) (neg2 b5) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b2) b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b208 : v 208 := u15x0 (d16992 v h) b508 (neg2 b329) b341 (neg2 b414) (neg2 b378) (neg2 b61) (neg2 b5) b7 (neg2 b36) (neg2 b323) (neg2 b293) b138 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b444 : v 444 := u10x0 (d16993 v h) b619 (neg2 b52) (neg2 b61) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b137) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b54 : ¬ v 54 := u4x3 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  have b104 : ¬ v 104 := u2x1 h.g8.c724 (neg2 b134)
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b52) (neg2 b56)
  have b40 : ¬ v 40 := u4x1 h.g6.c554 (neg2 b36) (neg2 b52) (neg2 b56)
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b596 : ¬ v 596 := u2x0 h.g37.c3271 b66
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u11x11 (d13132 v h) b596 (neg2 b98) b1 b373 b297 b475 (neg2 b378) b476 b7 b294 (neg2 b84)

theorem d16995 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 343 ∨ v 295 ∨ v 78 ∨ ¬ v 61 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b34 : v 34 := u13x1 (d16957 v h) (neg2 b508) b8 b343 b295 b78 b342 b294 (neg2 b75) (neg2 b73) (neg2 b20) b18 b476
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d16996 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 508 ∨ v 158 ∨ v 58 ∨ v 78 ∨ ¬ v 62 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 7 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b123 : v 123 := u17x5 (d16955 v h) b208 b508 b158 b7 b8 b58 b78 (neg2 b62) (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  exact u3x3 h.g16.c1455 (neg2 b297) (neg2 b91) b7

theorem d16997 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u7x0 (d16988 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b61 : v 61 := u7x0 (d16990 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b77 : v 77 := u2x0 h.g18.c1654 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b378 : ¬ v 378 := u7x0 (d16994 v h) b7 b8 (neg2 b20) b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b508 : ¬ v 508 := u10x0 (d16995 v h) b343 b295 b78 (neg2 b61) (neg2 b5) b8 (neg2 b20) b18 b476
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b208 : v 208 := u17x0 (d16996 v h) b508 b158 b58 b78 (neg2 b62) b294 (neg2 b75) (neg2 b73) b7 b8 (neg2 b36) (neg2 b293) (neg2 b20) b18 b509 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : v 298 := u7x2 (d10032 v h) b8 (neg2 b85) b295 (neg2 b293) b297 b294
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b52 : v 52 := u3x2 h.g17.c1467 (neg2 b298) (neg2 b104)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52) (neg2 b54)

theorem d16998 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 59 ∨ ¬ v 65 ∨ v 389 ∨ v 374 ∨ ¬ v 41 ∨ v 61 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b1 : ¬ v 1 := u4x0 h.g1.c113 (neg2 b2) (neg2 b41) (neg2 b42)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b540 : v 540 := u8x3 (d15115 v h) b5 b1 b389 (neg2 b377) b59 b444 (neg2 b69)
  exact u3x3 h.g31.c2684 (neg2 b540) (neg2 b65) b13

theorem d16999 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u6x0 (d16997 v h) b8 (neg2 b20) b18 b509 b476
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b77 : v 77 := u2x0 h.g18.c1658 (neg2 b65)
  have b5 : v 5 := u12x0 (d16998 v h) b59 (neg2 b65) b389 b374 (neg2 b41) b61 (neg2 b7) (neg2 b36) b18 b509 (neg2 b69)
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b378 : v 378 := u10x4 (d16923 v h) (neg2 b102) (neg2 b5) b8 (neg2 b36) b61 (neg2 b20) b18 b509 b476
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52)
  have b604 : ¬ v 604 := u3x0 h.g38.c3361 (neg2 b65) b23
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b204 : v 204 := u6x3 (d9852 v h) b79 (neg2 b77) b203 b202 b51
  exact u2x2 h.g11.c999 (neg2 b204) b100

theorem d17000 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 5 ∨ v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u6x0 (d16999 v h) b8 (neg2 b20) b18 b509 b476
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : v 7 := u6x0 (d16997 v h) b8 (neg2 b20) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b275 : ¬ v 275 := u4x0 (d16972 v h) (neg2 b508) (neg2 b323) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b331 : v 331 := u6x2 (d10070 v h) b90 b334 (neg2 b329) b333 b330
  have b377 : ¬ v 377 := u5x1 (d9717 v h) (neg2 b61) b390 b5 b389
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  exact u2x2 h.g26.c2282 b377 (neg2 b83)

theorem d17001 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 293 ∨ ¬ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b208 : v 208 := u13x0 (d16958 v h) b34 b8 b295 b78 (neg2 b36) b294 (neg2 b75) (neg2 b73) (neg2 b293) (neg2 b20) b18 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d17002 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b7 : v 7 := u6x0 (d16997 v h) b8 (neg2 b20) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u6x0 (d16999 v h) b8 (neg2 b20) b18 b509 b476
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b378 : v 378 := u12x0 (d17001 v h) b342 b294 (neg2 b75) (neg2 b73) (neg2 b7) b8 (neg2 b36) (neg2 b293) (neg2 b20) b18 b476
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b5 : v 5 := u7x1 (d17000 v h) (neg2 b426) b8 (neg2 b20) b18 b509 b476
  have b508 : ¬ v 508 := u10x0 (d16991 v h) (neg2 b329) (neg2 b61) (neg2 b5) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b2) b476
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d17003 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 323 ∨ ¬ v 477 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b444 : ¬ v 444 := u3x0 h.g26.c2305 (neg2 b64) b22
  have b576 : ¬ v 576 := u3x0 h.g35.c3063 (neg2 b64) b22
  exact u7x7 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b576 b444

theorem d17004 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u5x0 (d16908 v h) (neg2 b20) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b323 : v 323 := u5x0 (d16968 v h) (neg2 b20) b18 b509 b476
  have b36 : v 36 := u5x0 (d16985 v h) (neg2 b20) b18 b509 b476
  have b8 : v 8 := u5x0 (d17002 v h) (neg2 b20) b18 b509 b476
  have b208 : v 208 := u6x0 (d16901 v h) (neg2 b8) (neg2 b323) (neg2 b3) b509 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b508 : v 508 := u4x3 (d10463 v h) (neg2 b323) b33 b509
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b275 : ¬ v 275 := u4x0 (d16972 v h) (neg2 b508) (neg2 b323) (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b375 : v 375 := u4x2 (d10301 v h) (neg2 b83) b374 b373
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b64 : ¬ v 64 := u7x0 (d17003 v h) (neg2 b508) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b69)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b7 : v 7 := u8x3 (d16987 v h) (neg2 b378) b373 b540 b413 (neg2 b293) (neg2 b137) b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b317 : ¬ v 317 := u11x0 (d13260 v h) b546 b543 b542 b540 b539 b544 (neg2 b8) (neg2 b7) (neg2 b85) (neg2 b84)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b444 : ¬ v 444 := u3x2 (d15348 v h) (neg2 b612) (neg2 b508)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  exact u3x3 h.g35.c3062 (neg2 b576) (neg2 b63) b21

theorem d17005 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 7 ∨ v 8 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b477 : ¬ v 477 := u9x5 (d16952 v h) b8 b508 (neg2 b378) (neg2 b36) b394 b18 b509 (neg2 b69)
  have b444 : v 444 := u6x5 (d9498 v h) (neg2 b393) b20 b17 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b544 : ¬ v 544 := u5x0 (d15917 v h) (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b61)
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  exact u5x5 (d15476 v h) (neg2 b305) (neg2 b374) (neg2 b413) (neg2 b2) (neg2 b4)

theorem d17006 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 323 ∨ ¬ v 576 ∨ v 20 ∨ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b76 : v 76 := u2x0 h.g14.c1286 (neg2 b65)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b477 : v 477 := u10x7 (d16905 v h) b61 b199 b189 (neg2 b74) (neg2 b76) b79 (neg2 b323) b18 b476
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  exact u3x3 h.g26.c2311 (neg2 b445) (neg2 b293) b20

theorem d17007 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 323 ∨ v 8 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b61 : v 61 := u6x0 (d17006 v h) (neg2 b323) (neg2 b576) b20 b18 b476
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b444 : v 444 := u11x8 (d15660 v h) b8 b10 (neg2 b341) b507 (neg2 b379) b411 (neg2 b378) b508 b60 b18
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b34 : v 34 := u15x0 (d15744 v h) b586 b614 b509 (neg2 b36) b508 (neg2 b3) (neg2 b425) b583 b507 (neg2 b377) (neg2 b61) b60 (neg2 b33) b241
  have b544 : ¬ v 544 := u5x0 (d15917 v h) (neg2 b23) (neg2 b65) (neg2 b19) (neg2 b61)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u8x8 (d13505 v h) b544 b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60

theorem d17008 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b323 : v 323 := u6x0 (d17005 v h) b7 b8 b18 b509 b476
  have b61 : v 61 := u6x0 (d17006 v h) (neg2 b323) (neg2 b576) b20 b18 b476
  have b477 : v 477 := u6x0 (d17007 v h) (neg2 b323) b8 b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b394 : v 394 := u9x4 (d16952 v h) b8 b508 (neg2 b378) (neg2 b36) (neg2 b477) b18 b509 (neg2 b69)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  exact u15x15 (d16992 v h) b208 b508 (neg2 b329) b341 (neg2 b414) (neg2 b378) (neg2 b61) (neg2 b5) b7 (neg2 b36) (neg2 b323) (neg2 b293) b138 b509 b476

theorem d17009 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b7 : v 7 := u5x0 (d17008 v h) b8 b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d17010 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 7 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b293 : ¬ v 293 := u11x2 (d12765 v h) b576 b444 b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b477 : v 477 := u13x0 (d12698 v h) (neg2 b59) b612 b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d17011 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b444 : v 444 := u5x0 (d17010 v h) b7 b18 b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b293 : ¬ v 293 := u5x4 (d16945 v h) b7 b373 (neg2 b378) b375
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b35 : v 35 := u6x0 (d15402 v h) (neg2 b173) (neg2 b275) b614 (neg2 b61) b33
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d17012 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 377 ∨ v 422 ∨ v 414 ∨ ¬ v 7 ∨ v 375 ∨ ¬ v 8 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d17013 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 286 ∨ ¬ v 7 ∨ v 375 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ v 100 ∨ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b445 : ¬ v 445 := u9x0 (d17012 v h) (neg2 b377) b422 b414 (neg2 b7) b375 (neg2 b8) b18 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b544 : v 544 := u8x4 (d14960 v h) b6 (neg2 b377) b4 b444 (neg2 b85) b18 b60
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b282 : ¬ v 282 := u2x0 h.g15.c1340 (neg2 b64)
  have b283 : v 283 := u7x4 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b282 b285
  have b79 : v 79 := u10x0 (d14777 v h) (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177
  exact u3x3 h.g15.c1353 (neg2 b283) (neg2 b79) b18

theorem d17014 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 5 ∨ v 614 ∨ ¬ v 61 ∨ v 422 ∨ v 414 ∨ ¬ v 7 ∨ v 375 ∨ ¬ v 8 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 100 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b377 : ¬ v 377 := u9x1 (d17012 v h) (neg2 b445) b422 b414 (neg2 b7) b375 (neg2 b8) b18 (neg2 b69)
  have b35 : v 35 := u5x0 (d11437 v h) (neg2 b61) (neg2 b102) b614 (neg2 b287)
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d17015 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 614 ∨ ¬ v 341 ∨ ¬ v 61 ∨ v 422 ∨ v 414 ∨ ¬ v 7 ∨ v 375 ∨ ¬ v 8 ∨ v 20 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b445 : ¬ v 445 := u14x0 (d17014 v h) b5 b614 (neg2 b61) b422 b414 (neg2 b7) b375 (neg2 b8) (neg2 b102) (neg2 b36) b100 b18 (neg2 b69)
  have b444 : v 444 := u5x4 (d10346 v h) (neg2 b341) b20 b445 b443
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d17016 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b7 : v 7 := u4x0 (d17011 v h) b18 b509 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b61 : v 61 := u12x0 (d17013 v h) b286 (neg2 b7) b375 (neg2 b8) (neg2 b36) b508 b507 b100 b18 b509 (neg2 b69)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b5 : v 5 := u12x0 (d17015 v h) b614 (neg2 b341) (neg2 b61) b422 b414 (neg2 b7) b375 (neg2 b8) b20 b18 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b281 : ¬ v 281 := u8x4 (d15743 v h) b35 b34 b586 b614 b583 (neg2 b61) b241
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : ¬ v 378 := u7x2 (d14743 v h) (neg2 b411) (neg2 b8) b192 b20 b6 (neg2 b69)
  exact u2x2 h.g27.c2401 b378 b62

theorem d17017 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 5 ∨ ¬ v 378 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b477 : v 477 := u4x0 (d17016 v h) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b7 : v 7 := u4x0 (d17011 v h) b18 b509 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b61 : v 61 := u12x0 (d17013 v h) b286 (neg2 b7) b375 (neg2 b8) (neg2 b36) b508 b507 b100 b18 b509 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d17018 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 378 ∨ v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b7 : v 7 := u4x0 (d17011 v h) b18 b509 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b61 : v 61 := u12x0 (d17013 v h) b286 (neg2 b7) b375 (neg2 b8) (neg2 b36) b508 b507 b100 b18 b509 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b444 : v 444 := u6x0 (d17017 v h) b5 (neg2 b378) b18 b509 b476
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d17019 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 445 ∨ ¬ v 72 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ v 184 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d17020 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : ¬ v 20 := u4x0 (d17004 v h) b18 b509 b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b8 : v 8 := u4x0 (d17009 v h) b18 b509 b476
  have b323 : ¬ v 323 := u6x2 (d16901 v h) b208 (neg2 b8) (neg2 b3) b509 b476
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b7 : v 7 := u4x0 (d17011 v h) b18 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b61 : v 61 := u12x0 (d17013 v h) b286 (neg2 b7) b375 (neg2 b8) (neg2 b36) b508 b507 b100 b18 b509 (neg2 b69)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b477 : v 477 := u4x0 (d17016 v h) b18 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b5 : ¬ v 5 := u11x0 (d17019 v h) b445 (neg2 b72) (neg2 b7) (neg2 b8) (neg2 b36) b508 b507 b184 b509 (neg2 b69)
  have b378 : ¬ v 378 := u5x1 (d17018 v h) b5 b18 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d17021 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 382 ∨ v 58 ∨ v 78 ∨ v 410 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 81 ∨ ¬ v 63 ∨ v 586 ∨ v 614 ∨ v 583 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b24 : v 24 := u9x0 (d12458 v h) (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b409 : v 409 := u5x2 (d9727 v h) (neg2 b66) (neg2 b382) b410 b15
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d17022 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 16 ∨ v 409 ∨ v 473 ∨ ¬ v 382 ∨ v 579 ∨ v 410 ∨ v 505 ∨ ¬ v 281 ∨ ¬ v 341 ∨ v 61 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 2 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b506 : ¬ v 506 := u2x0 h.g29.c2525 b56
  have b24 : v 24 := u5x2 (d9948 v h) b61 (neg2 b382) b473 b474
  have b32 : v 32 := u5x2 (d9972 v h) b62 (neg2 b382) b505 b506
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b25 : ¬ v 25 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b32)
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b59 : v 59 := u5x0 (d9726 v h) (neg2 b382) b409 b410 b15
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  exact u3x3 h.g35.c3118 (neg2 b582) (neg2 b341) b28

end Cached8101.AsymSevenEight
