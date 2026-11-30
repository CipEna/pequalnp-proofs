import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup37

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17023 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 61 ∨ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b323 : ¬ v 323 := u8x0 (d15981 v h) (neg2 b3) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b34 : v 34 := u19x0 (d17021 v h) (neg2 b382) b58 b78 b410 (neg2 b281) (neg2 b44) b81 (neg2 b63) b586 b614 b583 (neg2 b2) (neg2 b137) (neg2 b102) b158 (neg2 b20) (neg2 b18) (neg2 b69)
  have b612 : ¬ v 612 := u7x0 (d12527 v h) (neg2 b508) (neg2 b34) b248 (neg2 b2) b258 (neg2 b18)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b473 : ¬ v 473 := u2x0 h.g27.c2395 (neg2 b317)
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b16 : v 16 := u3x2 h.g24.c2189 (neg2 b413) (neg2 b317)
  have b56 : v 56 := u17x0 (d17022 v h) (neg2 b16) b409 b473 (neg2 b382) b579 b410 b505 (neg2 b281) (neg2 b341) b61 (neg2 b3) b62 (neg2 b2) (neg2 b94) (neg2 b20) (neg2 b18)
  have b49 : ¬ v 49 := u4x2 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b56)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d17024 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 508 ∨ ¬ v 414 ∨ ¬ v 445 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 3 ∨ v 36 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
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
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u5x5 (d16910 v h) (neg2 b373) (neg2 b40) (neg2 b37) (neg2 b66) (neg2 b63)

theorem d17025 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 477 ∨ v 444 ∨ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b323 : v 323 := u10x0 (d17024 v h) (neg2 b508) (neg2 b414) (neg2 b445) (neg2 b477) (neg2 b378) (neg2 b3) b36 b7 (neg2 b69)
  have b576 : v 576 := u7x5 (d15617 v h) b17 (neg2 b323) (neg2 b477) (neg2 b93) b575 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  exact u9x9 (d16391 v h) (neg2 b426) b397 (neg2 b379) (neg2 b378) b59 (neg2 b21) (neg2 b293) (neg2 b20) (neg2 b18)

theorem d17026 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b477 : v 477 := u8x0 (d17023 v h) b61 b36 (neg2 b20) b8 b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b508 : ¬ v 508 := u9x0 (d17025 v h) (neg2 b477) b444 b36 (neg2 b20) b8 b7 (neg2 b18) b476
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b33 : v 33 := u8x6 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) (neg2 b34)
  have b15 : v 15 := u10x1 (d12530 v h) (neg2 b612) (neg2 b34) b62 b475 (neg2 b173) (neg2 b2) (neg2 b20) (neg2 b18) (neg2 b84)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b9 : v 9 := u7x0 (d12746 v h) (neg2 b379) (neg2 b293) b7 b1 (neg2 b347) (neg2 b84)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u3x3 h.g31.c2726 (neg2 b544) (neg2 b66) b16

theorem d17027 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 382 ∨ ¬ v 377 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 58 ∨ ¬ v 35 ∨ v 81 ∨ ¬ v 63 ∨ ¬ v 413 ∨ v 586 ∨ v 614 ∨ v 477 ∨ v 78 ∨ ¬ v 61 ∨ v 583 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 158 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b323 : ¬ v 323 := u8x0 (d15981 v h) (neg2 b3) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b34 : v 34 := u19x0 (d17021 v h) (neg2 b382) b58 b78 b410 (neg2 b281) (neg2 b44) b81 (neg2 b63) b586 b614 b583 (neg2 b2) (neg2 b137) (neg2 b102) b158 (neg2 b20) (neg2 b18) (neg2 b69)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d17028 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b61 : v 61 := u7x0 (d17026 v h) b36 (neg2 b20) b8 b7 b509 b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b444 : v 444 := u24x0 (d17027 v h) (neg2 b382) (neg2 b377) (neg2 b281) (neg2 b44) b58 (neg2 b35) b81 (neg2 b63) (neg2 b413) b586 b614 b477 b78 (neg2 b61) b583 (neg2 b2) (neg2 b137) (neg2 b102) b158 (neg2 b27) (neg2 b20) (neg2 b18) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b1 : v 1 := u8x2 (d13926 v h) b9 (neg2 b63) (neg2 b378) b7 b475 b476 (neg2 b84)
  have b33 : v 33 := u10x8 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 (neg2 b20)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d17029 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b61 : v 61 := u7x0 (d17026 v h) b36 (neg2 b20) b8 b7 b509 b476
  have b477 : v 477 := u7x0 (d17028 v h) b36 (neg2 b20) b8 b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b5 : ¬ v 5 := u10x2 (d16936 v h) b8 b413 (neg2 b378) b36 (neg2 b61) (neg2 b293) b138 b509 b476
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  exact u8x8 (d16987 v h) (neg2 b378) b373 b540 b7 b413 (neg2 b293) (neg2 b137) b476

theorem d17030 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 159 ∨ v 163 ∨ v 158 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 42 ∨ ¬ v 44 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b343 : v 343 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b78 : ¬ v 78 := u3x1 h.g20.c1814 (neg2 b343) b8
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b164 : v 164 := u6x5 (d9824 v h) b78 (neg2 b76) b163 b162 b42
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b48 : v 48 := u2x1 h.g9.c849 (neg2 b164)
  exact u4x4 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44) (neg2 b48)

theorem d17031 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 257 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d17032 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ v 5 ∨ v 390 ∨ ¬ v 508 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 36 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  exact u3x3 h.g29.c2553 (neg2 b508) (neg2 b59) b33

theorem d17033 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 422 ∨ ¬ v 614 ∨ v 390 ∨ ¬ v 3 ∨ ¬ v 508 ∨ ¬ v 44 ∨ v 61 ∨ ¬ v 36 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b335 : v 335 := u8x0 (d17032 v h) b5 b390 (neg2 b508) (neg2 b44) b61 (neg2 b36) b17
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b59 : v 59 := u5x0 (d9716 v h) (neg2 b377) b390 b5 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d17034 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 42 ∨ ¬ v 378 ∨ v 477 ∨ v 61 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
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
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b76 : v 76 := u2x0 h.g14.c1284 (neg2 b63)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b282 : ¬ v 282 := u2x0 h.g15.c1339 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b323 : ¬ v 323 := u8x0 (d15981 v h) (neg2 b3) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b343 : ¬ v 343 := u15x0 (d17030 v h) b159 b163 b158 (neg2 b75) (neg2 b73) (neg2 b76) b42 (neg2 b44) b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)
  have b346 : v 346 := u7x6 (d10088 v h) b8 (neg2 b85) b342 b343 (neg2 b341) b345
  have b99 : ¬ v 99 := u3x1 h.g21.c1835 (neg2 b346) b8
  have b98 : ¬ v 98 := u3x1 h.g20.c1834 (neg2 b346) b7
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b612 : ¬ v 612 := u6x0 (d17031 v h) b257 (neg2 b508) (neg2 b36) (neg2 b20) b258
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b5 : v 5 := u10x0 (d17033 v h) b422 (neg2 b614) b390 (neg2 b3) (neg2 b508) (neg2 b44) b61 (neg2 b36) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b283 : v 283 := u6x3 (d10014 v h) b89 (neg2 b281) b286 b282 b285
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b162 : v 162 := u6x3 (d9825 v h) (neg2 b82) (neg2 b76) b163 b42 b164
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  have b38 : ¬ v 38 := u4x1 h.g6.c524 (neg2 b36) (neg2 b44) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g4.c384 (neg2 b20) (neg2 b44) (neg2 b46)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b58 : v 58 := u6x0 (d9788 v h) (neg2 b73) b114 b113 b17 b112
  have b4 : v 4 := u3x2 h.g15.c1352 (neg2 b283) (neg2 b78)
  have b1 : v 1 := u7x5 (d13827 v h) (neg2 b58) (neg2 b378) b476 b475 b7 (neg2 b84)
  exact u4x4 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3) (neg2 b4)

theorem d17035 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 98 ∨ v 91 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 124 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b127 : ¬ v 127 := u2x0 h.g8.c705 b46
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b41 : v 41 := u6x5 (d9800 v h) b58 (neg2 b76) b127 b128 b129
  exact u4x4 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d17036 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 413 ∨ ¬ v 378 ∨ ¬ v 341 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b1 : v 1 := u7x5 (d13827 v h) (neg2 b58) (neg2 b378) b476 b475 b7 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b3 : ¬ v 3 := u4x2 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b12)
  exact u3x3 h.g24.c2183 (neg2 b413) (neg2 b275) b3

theorem d17037 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 342 ∨ ¬ v 76 ∨ v 159 ∨ v 42 ∨ ¬ v 44 ∨ ¬ v 341 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  exact u15x15 (d17030 v h) (neg2 b343) b159 b163 b158 (neg2 b75) (neg2 b73) (neg2 b76) b42 (neg2 b44) b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)

theorem d17038 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 58 ∨ v 614 ∨ v 42 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 341 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b76 : v 76 := u2x0 h.g14.c1287 (neg2 b66)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b98 : ¬ v 98 := u15x0 (d17037 v h) (neg2 b75) (neg2 b73) b342 (neg2 b76) b159 b42 (neg2 b44) (neg2 b341) b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b91 : v 91 := u11x2 (d17035 v h) b58 b98 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b78 : ¬ v 78 := u12x0 (d13984 v h) b298 b346 b342 b294 b297 b345 b7 b475 b8 b476 (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b163 : v 163 := u6x2 (d9824 v h) b78 (neg2 b76) b162 b42 b164
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b47 : v 47 := u2x1 h.g9.c846 (neg2 b163)
  exact u4x4 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44) (neg2 b47)

theorem d17039 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 477 ∨ v 61 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u6x0 (d17029 v h) (neg2 b20) b8 b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b508 : ¬ v 508 := u11x0 (d17034 v h) b42 (neg2 b378) b477 b61 b34 (neg2 b36) (neg2 b20) b8 b7 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b102 : ¬ v 102 := u13x0 (d17038 v h) b58 b614 b42 (neg2 b281) (neg2 b44) (neg2 b341) b34 (neg2 b36) (neg2 b20) b8 b7 b476
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b584 : v 584 := u6x4 (d10221 v h) (neg2 b281) b34 b586 (neg2 b95) b583
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b63 : ¬ v 63 := u3x1 h.g36.c3144 (neg2 b584) b37
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d17040 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 343 ∨ v 342 ∨ ¬ v 341 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  have b345 : v 345 := u7x5 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b346
  exact u3x3 (d12534 v h) (neg2 b345) (neg2 b173) (neg2 b208)

theorem d17041 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 61 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u6x0 (d17029 v h) (neg2 b20) b8 b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b378 : ¬ v 378 := u8x0 (d17039 v h) b477 b61 (neg2 b20) b8 b7 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b98 : ¬ v 98 := u6x0 (d17040 v h) b343 b342 (neg2 b341) b7 (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b159 : v 159 := u6x3 (d9820 v h) b78 (neg2 b75) b158 b157 b34
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b208 : v 208 := u5x2 (d10320 v h) (neg2 b99) b8 b207 b206
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  exact u7x7 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b345 b346

theorem d17042 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 477 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b138 : ¬ v 138 := u4x0 h.g41.c3773 (neg2 b208) (neg2 b414) (neg2 b477)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b612 : ¬ v 612 := u6x0 (d17031 v h) b257 (neg2 b508) (neg2 b36) (neg2 b20) b258
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b33 : ¬ v 33 := u9x8 (d15843 v h) (neg2 b35) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b52)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  exact u2x2 h.g37.c3247 b382 b66

theorem d17043 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 158 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 58 ∨ v 78 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d17044 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b208 : v 208 := u12x0 (d17043 v h) b158 (neg2 b75) (neg2 b73) b58 b78 b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d17045 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 477 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b36 : v 36 := u6x0 (d17029 v h) (neg2 b20) b8 b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u7x0 (d17044 v h) b34 (neg2 b36) (neg2 b20) b8 b7 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u13x13 (d17038 v h) (neg2 b102) b58 b614 b42 (neg2 b281) (neg2 b44) (neg2 b341) b34 (neg2 b36) (neg2 b20) b8 b7 b476

theorem d17046 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 91 ∨ v 42 ∨ v 58 ∨ ¬ v 44 ∨ v 342 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 341 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b98 : v 98 := u11x1 (d17035 v h) b58 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  exact u15x15 (d17037 v h) (neg2 b98) (neg2 b75) (neg2 b73) b342 (neg2 b76) b159 b42 (neg2 b44) (neg2 b341) b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)

theorem d17047 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u6x0 (d17029 v h) (neg2 b20) b8 b7 b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u7x0 (d17044 v h) b34 (neg2 b36) (neg2 b20) b8 b7 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b61 : v 61 := u7x1 (d17041 v h) b477 (neg2 b20) b8 b7 b509 b476
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b208 : v 208 := u7x0 (d17045 v h) b477 (neg2 b20) b8 b7 b509 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : ¬ v 102 := u16x0 (d17046 v h) b91 b42 b58 (neg2 b44) b342 (neg2 b75) (neg2 b73) (neg2 b76) (neg2 b341) b34 (neg2 b36) (neg2 b20) b8 b7 (neg2 b69)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b508 : ¬ v 508 := u5x3 (d10494 v h) b476 b475 (neg2 b243) (neg2 b208)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b63 : ¬ v 63 := u7x3 (d16054 v h) b37 b614 b586 b34 (neg2 b281) b583
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d17048 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  exact u9x9 (d17042 v h) (neg2 b378) (neg2 b477) b444 (neg2 b377) (neg2 b36) (neg2 b20) b8 b509 b476

theorem d17049 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u6x0 (d17029 v h) (neg2 b20) b8 b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b378 : v 378 := u7x0 (d17044 v h) b34 (neg2 b36) (neg2 b20) b8 b7 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b477 : v 477 := u6x0 (d17047 v h) (neg2 b20) b8 b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b508 : v 508 := u5x3 (d10126 v h) b34 (neg2 b329) b509 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b138 : ¬ v 138 := u4x0 h.g41.c3773 (neg2 b208) (neg2 b414) (neg2 b477)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b612 : ¬ v 612 := u6x0 (d17031 v h) b257 (neg2 b508) (neg2 b36) (neg2 b20) b258
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b61 : v 61 := u8x0 (d17048 v h) (neg2 b477) (neg2 b378) (neg2 b36) (neg2 b20) b8 b509 b476
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b331 : v 331 := u6x2 (d10070 v h) b90 b334 (neg2 b329) b333 b330
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b444 : v 444 := u9x2 (d17042 v h) (neg2 b378) (neg2 b477) (neg2 b377) (neg2 b36) (neg2 b20) b8 b509 b476
  have b33 : ¬ v 33 := u9x8 (d15843 v h) (neg2 b35) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b9 : v 9 := u9x4 (d14566 v h) b275 (neg2 b379) (neg2 b378) (neg2 b63) b7 (neg2 b21) b59 (neg2 b20)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17050 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 413 ∨ ¬ v 341 ∨ v 20 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17051 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 61 ∨ v 583 ∨ ¬ v 377 ∨ ¬ v 380 ∨ v 78 ∨ v 79 ∨ ¬ v 281 ∨ ¬ v 44 ∨ v 586 ∨ v 614 ∨ v 159 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ v 199 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b76 : v 76 := u2x0 h.g14.c1287 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b35 : v 35 := u8x0 (d15743 v h) b34 b586 b614 (neg2 b281) b583 (neg2 b61) b241
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b39 : ¬ v 39 := u4x1 h.g6.c525 (neg2 b36) (neg2 b44) (neg2 b47)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44)
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  exact u2x2 h.g25.c2248 (neg2 b433) b46

theorem d17052 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 34 ∨ ¬ v 61 ∨ v 477 ∨ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b19 : v 19 := u9x0 (d6513 v h) (neg2 b61) b444 b443 b575 b20 b475 (neg2 b93) b476
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b612 : v 612 := u13x2 (d12698 v h) b477 (neg2 b59) b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  exact u3x3 h.g39.c3439 (neg2 b612) (neg2 b61) b35

theorem d17053 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u5x0 (d17049 v h) b8 b7 b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b78 : ¬ v 78 := u12x0 (d13984 v h) b298 b346 b342 b294 b297 b345 b7 b475 b8 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b583 : ¬ v 583 := u2x0 h.g35.c3130 (neg2 b83)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b61 : v 61 := u6x0 (d17050 v h) (neg2 b413) (neg2 b341) b20 b7 b476
  have b34 : v 34 := u19x0 (d17051 v h) (neg2 b61) b583 (neg2 b377) (neg2 b380) b78 b79 (neg2 b281) (neg2 b44) b586 b614 b159 (neg2 b102) (neg2 b36) b508 b507 b199 b509 (neg2 b69)
  have b444 : v 444 := u8x0 (d17052 v h) (neg2 b34) (neg2 b61) b477 b20 b7 b509 b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b544 : v 544 := u5x2 (d10135 v h) b305 b546 b543 (neg2 b85)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : ¬ v 23 := u5x1 (d15917 v h) (neg2 b544) (neg2 b65) (neg2 b19) (neg2 b61)
  exact u3x3 h.g26.c2306 (neg2 b444) (neg2 b65) b23

theorem d17054 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : ¬ v 20 := u5x0 (d17049 v h) b8 b7 b509 b476
  have b477 : v 477 := u5x0 (d17053 v h) b8 b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d17055 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : ¬ v 20 := u5x0 (d17049 v h) b8 b7 b509 b476
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b477 : v 477 := u5x0 (d17053 v h) b8 b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b341 : ¬ v 341 := u2x1 h.g25.c2228 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b444 : v 444 := u5x0 (d17054 v h) b8 b7 b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  exact u15x15 (d16992 v h) b208 b508 (neg2 b329) b341 (neg2 b414) (neg2 b378) (neg2 b61) (neg2 b5) b7 (neg2 b36) (neg2 b323) (neg2 b293) b138 b509 b476

theorem d17056 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ v 444 ∨ ¬ v 102 ∨ v 248 ∨ ¬ v 508 ∨ v 586 ∨ v 614 ∨ v 583 ∨ v 375 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b37 : v 37 := u7x0 (d16054 v h) b614 b586 (neg2 b63) b34 (neg2 b281) b583
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b373 : ¬ v 373 := u5x0 (d16910 v h) (neg2 b40) (neg2 b37) (neg2 b66) (neg2 b63)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b2 : v 2 := u3x2 h.g23.c2057 (neg2 b374) (neg2 b281)
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  exact u8x8 (d14326 v h) (neg2 b2) b81 (neg2 b24) (neg2 b21) (neg2 b57) b248 (neg2 b18) b247

theorem d17057 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 386 ∨ v 444 ∨ ¬ v 379 ∨ ¬ v 63 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g24.c2111 (neg2 b397) b45

theorem d17058 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 317 ∨ ¬ v 59 ∨ v 582 ∨ ¬ v 26 ∨ ¬ v 414 ∨ v 444 ∨ v 579 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b572 : v 572 := u6x3 (d10194 v h) (neg2 b317) b16 b574 b571 (neg2 b92)
  have b580 : v 580 := u6x5 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94)
  have b3 : v 3 := u3x2 h.g34.c3017 (neg2 b572) (neg2 b59)
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d17060 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 373 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u5x5 (d16910 v h) (neg2 b373) (neg2 b40) (neg2 b37) (neg2 b66) (neg2 b63)

theorem d17061 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 444 ∨ ¬ v 379 ∨ v 579 ∨ v 411 ∨ ¬ v 102 ∨ v 248 ∨ ¬ v 94 ∨ ¬ v 508 ∨ v 586 ∨ v 614 ∨ v 583 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b281 : ¬ v 281 := u15x0 (d17056 v h) b34 b444 (neg2 b102) b248 (neg2 b508) b586 b614 b583 b375 b477 (neg2 b378) (neg2 b20) (neg2 b18) b476
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b386 : ¬ v 386 := u2x0 h.g23.c2080 (neg2 b329)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b59 : v 59 := u11x0 (d17057 v h) b386 b444 (neg2 b379) (neg2 b63) b477 (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b373 : v 373 := u7x1 (d16359 v h) b374 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b9 : v 9 := u5x2 (d9721 v h) (neg2 b63) (neg2 b379) b397 b398
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b138 : ¬ v 138 := u13x0 (d17058 v h) (neg2 b317) (neg2 b59) b582 (neg2 b26) (neg2 b414) b444 b579 (neg2 b94) (neg2 b20) (neg2 b8) (neg2 b18) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b32 : v 32 := u6x0 (d10210 v h) (neg2 b317) b582 b579 (neg2 b94) b580
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d17062 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 444 ∨ ¬ v 379 ∨ ¬ v 63 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b386 : v 386 := u11x1 (d17057 v h) b59 b444 (neg2 b379) (neg2 b63) b477 (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  exact u4x4 (d15634 v h) b17 (neg2 b275) (neg2 b323) b444

theorem d17063 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 317 ∨ v 576 ∨ v 444 ∨ ¬ v 27 ∨ v 477 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b578 : v 578 := u6x3 (d10205 v h) b24 (neg2 b317) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d17064 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 382 ∨ ¬ v 379 ∨ v 579 ∨ v 411 ∨ ¬ v 102 ∨ v 248 ∨ ¬ v 94 ∨ ¬ v 508 ∨ v 586 ∨ v 614 ∨ v 583 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : v 34 := u19x0 (d17061 v h) b444 (neg2 b379) b579 b411 (neg2 b102) b248 (neg2 b94) (neg2 b508) b586 b614 b583 b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b59 : v 59 := u10x0 (d17062 v h) b444 (neg2 b379) (neg2 b63) b477 (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b373 : v 373 := u7x1 (d16359 v h) b374 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b24 : v 24 := u7x0 (d17063 v h) (neg2 b317) b576 b444 (neg2 b27) b477 b476
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b329 : v 329 := u2x1 h.g26.c2271 (neg2 b442)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  exact u6x6 (d10210 v h) b32 (neg2 b317) b582 b579 (neg2 b94) b580

theorem d17065 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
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
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b444 : v 444 := u19x0 (d17064 v h) (neg2 b382) (neg2 b379) b579 b411 (neg2 b102) b248 (neg2 b94) (neg2 b508) b586 b614 b583 b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : v 1 := u8x2 (d13926 v h) b9 (neg2 b63) (neg2 b378) b7 b475 b476 (neg2 b84)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d17066 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 36 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b76 : v 76 := u2x0 h.g14.c1284 (neg2 b63)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b379 : ¬ v 379 := u10x2 (d17062 v h) b59 b444 (neg2 b63) b477 (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b98 : v 98 := u11x1 (d17035 v h) b58 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  have b346 : v 346 := u7x5 (d10537 v h) b7 b379 (neg2 b341) b58 b70 b345
  exact u3x3 h.g20.c1834 (neg2 b346) (neg2 b98) b7

theorem d17067 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ v 582 ∨ v 579 ∨ v 612 ∨ ¬ v 138 ∨ v 411 ∨ ¬ v 59 ∨ ¬ v 102 ∨ ¬ v 94 ∨ v 444 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b414 : ¬ v 414 := u13x5 (d17058 v h) (neg2 b138) (neg2 b317) (neg2 b59) b582 (neg2 b26) b444 b579 (neg2 b94) (neg2 b20) (neg2 b8) (neg2 b18) (neg2 b69)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d17068 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ ¬ v 36 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b59 : v 59 := u10x0 (d17066 v h) (neg2 b508) b444 (neg2 b36) b477 (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b373 : v 373 := u7x1 (d16359 v h) b374 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b19 : ¬ v 19 := u5x1 (d13677 v h) (neg2 b94) (neg2 b138) (neg2 b18) (neg2 b173)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b614 : v 614 := u15x0 (d17067 v h) b582 b579 b612 (neg2 b138) b411 (neg2 b59) (neg2 b102) (neg2 b94) b444 b34 (neg2 b20) (neg2 b8) (neg2 b18) (neg2 b69)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b32 : v 32 := u5x0 (d10363 v h) (neg2 b365) b477 b476 b475
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d17069 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 422 ∨ v 508 ∨ v 444 ∨ ¬ v 377 ∨ v 507 ∨ ¬ v 36 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b393 : v 393 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d17070 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ ¬ v 102 ∨ v 576 ∨ v 614 ∨ v 508 ∨ v 444 ∨ ¬ v 377 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b24 : v 24 := u12x0 (d12291 v h) b576 b444 b509 (neg2 b317) b507 b443 b575 b508 (neg2 b36) (neg2 b20) (neg2 b93)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d17072 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 59 ∨ v 414 ∨ ¬ v 347 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b10 : v 10 := u8x1 (d13685 v h) (neg2 b347) b4 b572 (neg2 b92) b571 b411 b60
  have b21 : v 21 := u8x5 (d12307 v h) (neg2 b59) (neg2 b347) (neg2 b6) b3 b414 b17 (neg2 b93)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d17073 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u7x0 (d17065 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b508 : ¬ v 508 := u10x0 (d17068 v h) b444 (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b393 : ¬ v 393 := u10x0 (d17069 v h) b422 b508 b444 (neg2 b377) b507 (neg2 b36) (neg2 b8) b509 (neg2 b69)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b102 : ¬ v 102 := u13x1 (d17070 v h) b612 b576 b614 b508 b444 (neg2 b377) b34 (neg2 b36) (neg2 b20) (neg2 b8) b509 (neg2 b69)
  have b281 : ¬ v 281 := u9x5 (d15692 v h) b34 b614 b586 b612 b584 b583 b242 b241
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : ¬ v 137 := u6x4 (d13723 v h) b413 b414 (neg2 b378) b7 (neg2 b69)
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d17074 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 61 ∨ ¬ v 36 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b444 : v 444 := u10x1 (d17068 v h) (neg2 b508) (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b33 : v 33 := u10x8 (d15512 v h) (neg2 b173) (neg2 b27) b17 (neg2 b275) b477 (neg2 b444) b475 (neg2 b508) b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d17075 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u7x0 (d17065 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b61 : v 61 := u7x0 (d17073 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u10x0 (d17074 v h) (neg2 b61) (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b29 : v 29 := u5x1 (d10362 v h) (neg2 b347) b477 b476 b475
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b576 : v 576 := u10x8 (d13158 v h) (neg2 b374) (neg2 b347) (neg2 b29) b475 b476 b17 b7 (neg2 b93) b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  exact u5x5 (d10121 v h) b35 (neg2 b335) b509 b508 b507

theorem d17076 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u7x0 (d17065 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b61 : v 61 := u7x0 (d17073 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u10x0 (d17074 v h) (neg2 b61) (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b59 : v 59 := u8x0 (d17075 v h) b444 b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b281 : ¬ v 281 := u9x5 (d15692 v h) b34 b614 b586 b612 b584 b583 b242 b241
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b137 : ¬ v 137 := u6x4 (d13723 v h) b413 b414 (neg2 b378) b7 (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d17077 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b36 : v 36 := u7x0 (d17065 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u7x0 (d17073 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u10x0 (d17074 v h) (neg2 b61) (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b444 : v 444 := u7x0 (d17076 v h) b477 (neg2 b378) (neg2 b20) b7 b509 b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b323 : ¬ v 323 := u6x3 (d16332 v h) (neg2 b275) (neg2 b36) (neg2 b8) b508 b60
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b63 : ¬ v 63 := u8x0 (d15553 v h) (neg2 b20) (neg2 b36) b614 (neg2 b347) (neg2 b275) (neg2 b444) b33
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d17078 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 275 ∨ ¬ v 287 ∨ v 444 ∨ ¬ v 63 ∨ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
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
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b413 : ¬ v 413 := u10x0 (d16245 v h) (neg2 b287) (neg2 b20) (neg2 b8) (neg2 b477) (neg2 b378) (neg2 b377) b59 (neg2 b376) (neg2 b18)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b576 : v 576 := u11x7 (d13212 v h) (neg2 b477) b298 (neg2 b208) b373 b17 b7 (neg2 b173) b444 b294 (neg2 b84)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b9 : v 9 := u9x4 (d14566 v h) b275 (neg2 b379) (neg2 b378) (neg2 b63) b7 (neg2 b21) b59 (neg2 b20)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17079 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 25 ∨ v 462 ∨ v 450 ∨ ¬ v 379 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b45 : ¬ v 45 := u4x3 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b41)
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  exact u5x5 (d9936 v h) b61 (neg2 b379) b21 b461 b462

theorem d17080 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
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
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b579 : ¬ v 579 := u2x0 h.g35.c3088 (neg2 b82)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b59 : v 59 := u13x0 (d17078 v h) b275 (neg2 b287) b444 (neg2 b63) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) (neg2 b69)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b373 : v 373 := u11x3 (d13212 v h) (neg2 b477) b298 (neg2 b208) b17 b7 (neg2 b173) b576 b444 b294 (neg2 b84)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2268 (neg2 b441)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b580 : v 580 := u6x5 (d10208 v h) b28 (neg2 b293) b582 b579 (neg2 b94)
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  have b29 : v 29 := u3x2 h.g35.c3103 (neg2 b580) (neg2 b63)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b61 : v 61 := u8x0 (d17079 v h) b21 (neg2 b29) (neg2 b25) b462 b450 (neg2 b379) b17
  exact u6x6 (d15911 v h) (neg2 b508) (neg2 b25) (neg2 b173) (neg2 b61) (neg2 b33) b476

theorem d17081 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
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
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b444 : v 444 := u10x0 (d17080 v h) (neg2 b508) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b612 : ¬ v 612 := u3x0 (d15348 v h) (neg2 b508) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  exact u13x13 (d12465 v h) b9 b81 (neg2 b63) b374 b476 (neg2 b378) b475 (neg2 b137) (neg2 b365) b248 b7 (neg2 b57) (neg2 b69)

theorem d17082 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 444 ∨ ¬ v 347 ∨ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b508 : ¬ v 508 := u9x0 (d17081 v h) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : v 33 := u9x1 (d13513 v h) b508 b36 (neg2 b378) b7 b476 b475 b507 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b63 : ¬ v 63 := u13x4 (d17078 v h) b59 b275 (neg2 b287) b444 b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) (neg2 b69)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b576 : v 576 := u9x7 (d13225 v h) (neg2 b375) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b444
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b612 : v 612 := u5x3 (d10276 v h) b36 (neg2 b293) b614 (neg2 b102)
  exact u3x3 h.g39.c3443 (neg2 b612) (neg2 b65) b39

theorem d17083 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b477 : v 477 := u6x0 (d17077 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u9x0 (d17081 v h) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b341 : ¬ v 341 := u5x3 (d16345 v h) b36 (neg2 b378) b509 b508
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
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
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b59 : v 59 := u11x0 (d17082 v h) b444 (neg2 b347) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b33 : v 33 := u12x7 (d13257 v h) (neg2 b59) b443 b575 b509 (neg2 b208) b36 b476 (neg2 b173) b576 b444 (neg2 b102)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b41 : v 41 := u9x0 (d13183 v h) b482 b507 b508 (neg2 b27) (neg2 b59) (neg2 b33) b509 b17
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b21 : v 21 := u3x2 h.g35.c3078 (neg2 b578) (neg2 b347)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b14 : v 14 := u5x3 (d9920 v h) b60 (neg2 b381) b438 b437
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d17084 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u6x0 (d17077 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b508 : ¬ v 508 := u9x0 (d17081 v h) b36 (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b444 : v 444 := u7x0 (d17083 v h) b36 (neg2 b378) (neg2 b20) b7 b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b295 : v 295 := u7x3 (d10030 v h) b7 (neg2 b84) b298 (neg2 b293) b297 b294
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  exact u3x3 h.g31.c2681 (neg2 b540) (neg2 b61) b5

theorem d17085 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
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
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b576 : v 576 := u9x7 (d13225 v h) (neg2 b375) (neg2 b27) b475 b476 b17 b7 (neg2 b93) b444
  have b64 : ¬ v 64 := u7x0 (d17003 v h) (neg2 b508) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b69)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u9x4 (d12578 v h) b7 (neg2 b293) b476 (neg2 b378) b475 b540 b373 (neg2 b84)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b434 : ¬ v 434 := u2x0 h.g25.c2250 (neg2 b353)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d17086 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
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
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b59 : v 59 := u10x0 (d17085 v h) b444 (neg2 b508) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) b7 (neg2 b18) b476
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b375 : ¬ v 375 := u9x0 (d13238 v h) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b576 b444
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b414 : ¬ v 414 := u4x2 h.g41.c3773 (neg2 b138) (neg2 b208) (neg2 b477)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g34.c3039 (neg2 b574) (neg2 b365)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  exact u4x4 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20) (neg2 b24)

theorem d17087 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 18 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u10x0 (d17086 v h) (neg2 b508) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b68 : ¬ v 68 := u8x5 (d16263 v h) (neg2 b20) (neg2 b8) (neg2 b508) (neg2 b444) b393 b60 (neg2 b18)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b64 : ¬ v 64 := u7x0 (d17003 v h) (neg2 b508) (neg2 b36) (neg2 b323) (neg2 b477) (neg2 b20) (neg2 b69)
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  exact u8x8 (d16987 v h) (neg2 b378) b373 b540 b7 b413 (neg2 b293) (neg2 b137) b476

theorem d17088 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u6x0 (d17084 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b477 : v 477 := u6x0 (d17077 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u9x0 (d17087 v h) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b576 : v 576 := u9x7 (d13238 v h) (neg2 b375) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b444
  have b137 : ¬ v 137 := u4x1 (d12480 v h) (neg2 b375) (neg2 b69) b414
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b377 : ¬ v 377 := u10x6 (d16245 v h) (neg2 b413) (neg2 b287) (neg2 b20) (neg2 b8) (neg2 b477) (neg2 b378) b59 (neg2 b376) (neg2 b18)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d17089 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 548 ∨ v 576 ∨ ¬ v 75 ∨ v 444 ∨ v 508 ∨ v 507 ∨ ¬ v 36 ∨ ¬ v 477 ∨ ¬ v 20 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : ¬ v 27 := u11x5 (d12471 v h) b24 (neg2 b445) b576 b548 (neg2 b477) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  exact u3x3 h.g28.c2437 (neg2 b477) (neg2 b287) b27

theorem d17090 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 444 ∨ v 414 ∨ ¬ v 36 ∨ ¬ v 477 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b413 : v 413 := u6x0 (d13723 v h) b414 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u3x3 h.g24.c2184 (neg2 b413) (neg2 b287) b6

theorem d17091 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b36 : v 36 := u6x0 (d17084 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b477 : v 477 := u6x0 (d17077 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b508 : ¬ v 508 := u9x0 (d17087 v h) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b68 : ¬ v 68 := u8x5 (d16246 v h) (neg2 b20) b508 (neg2 b8) b444 (neg2 b477) b60 (neg2 b18)
  have b59 : v 59 := u7x0 (d17088 v h) b444 (neg2 b378) (neg2 b20) b7 b509 b476
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b614 : ¬ v 614 := u12x0 (d17089 v h) b548 b576 (neg2 b75) b444 b508 b507 (neg2 b36) (neg2 b477) (neg2 b20) b509 (neg2 b69)
  have b243 : ¬ v 243 := u9x0 (d17090 v h) b444 b414 (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b8) b7 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b377 : ¬ v 377 := u13x6 (d17070 v h) b612 (neg2 b102) b576 b614 b508 b444 b34 (neg2 b36) (neg2 b20) (neg2 b8) b509 (neg2 b69)
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b10 : v 10 := u3x1 (d11995 v h) b377 (neg2 b59)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b137 : ¬ v 137 := u6x4 (d13723 v h) b413 b414 (neg2 b378) b7 (neg2 b69)
  have b19 : v 19 := u8x4 (d13752 v h) (neg2 b347) b575 b21 b576 b443 b444 (neg2 b93)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  exact u4x4 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d17092 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b477 : v 477 := u6x0 (d17077 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b36 : v 36 := u6x0 (d17084 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u9x0 (d17087 v h) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b444 : v 444 := u6x0 (d17091 v h) (neg2 b378) (neg2 b20) b7 b509 b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b137 : ¬ v 137 := u4x1 (d12480 v h) (neg2 b375) (neg2 b69) b414
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  exact u2x2 (d8448 v h) (neg2 b411) b3

theorem d17093 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 62 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  exact u12x12 (d13790 v h) b7 b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)

theorem d17094 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 98 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b33 : v 33 := u9x3 (d16926 v h) b7 b124 (neg2 b208) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d17095 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u6x0 (d17040 v h) b343 b342 (neg2 b341) b7 (neg2 b69)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b208 : ¬ v 208 := u8x0 (d17094 v h) b98 b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : v 345 := u7x5 (d10086 v h) b7 (neg2 b84) b342 b343 (neg2 b341) b346
  have b91 : ¬ v 91 := u3x1 h.g20.c1827 (neg2 b345) b7
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b3 : v 3 := u6x4 (d9784 v h) b58 (neg2 b72) b109 b108 b107
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d17096 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 20 ∨ ¬ v 8 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b98 : v 98 := u8x1 (d17094 v h) (neg2 b208) b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : v 297 := u11x1 (d13992 v h) (neg2 b98) b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  exact u4x4 (d12486 v h) (neg2 b297) (neg2 b27) (neg2 b173) (neg2 b208)

theorem d17097 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u5x0 (d17092 v h) (neg2 b20) b7 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b341 : ¬ v 341 := u7x0 (d17095 v h) b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b208 : ¬ v 208 := u7x0 (d17096 v h) b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b91 : ¬ v 91 := u3x1 h.g16.c1455 (neg2 b297) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d17098 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 477 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b20 : ¬ v 20 := u4x0 (d17097 v h) b7 b509 b476
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b612 : v 612 := u13x2 (d12698 v h) b477 (neg2 b59) b476 b475 b17 b509 (neg2 b29) b207 b20 (neg2 b93) (neg2 b102) b206
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b540 : v 540 := u7x3 (d11388 v h) (neg2 b311) (neg2 b445) b539 b542 (neg2 b84) (neg2 b19)
  have b11 : v 11 := u9x1 (d12687 v h) (neg2 b373) b542 (neg2 b341) b539 b17 b20 (neg2 b93) (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  exact u3x3 h.g39.c3442 (neg2 b612) (neg2 b64) b38

theorem d17099 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d17097 v h) b7 b509 b476
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b444 : v 444 := u5x0 (d17098 v h) b477 b7 b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b58 : ¬ v 58 := u3x1 h.g20.c1813 (neg2 b343) b7
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b381 : v 381 := u2x0 h.g33.c2957 (neg2 b83)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  exact u8x8 (d10985 v h) (neg2 b381) b11 (neg2 b84) b542 b13 b540 b375 b373

theorem d17100 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b20 : ¬ v 20 := u4x0 (d17097 v h) b7 b509 b476
  have b477 : v 477 := u4x0 (d17099 v h) b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d17101 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : v 8 := u4x0 (d17055 v h) b7 b509 b476
  have b20 : ¬ v 20 := u4x0 (d17097 v h) b7 b509 b476
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b477 : v 477 := u4x0 (d17099 v h) b7 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b444 : v 444 := u4x0 (d17100 v h) b7 b509 b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b3 : ¬ v 3 := u6x3 (d16901 v h) b208 (neg2 b8) (neg2 b323) b509 b476
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b137 : ¬ v 137 := u4x1 h.g40.c3564 (neg2 b69) (neg2 b375) (neg2 b413)
  have b138 : ¬ v 138 := u3x2 (d10450 v h) (neg2 b444) (neg2 b413)
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d17102 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b76 : v 76 := u2x0 h.g14.c1287 (neg2 b66)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b283 : v 283 := u7x4 (d10017 v h) (neg2 b84) b2 (neg2 b281) b286 b282 b285
  have b82 : v 82 := u2x1 h.g15.c1349 (neg2 b283)
  have b58 : ¬ v 58 := u3x1 h.g15.c1351 (neg2 b283) b2
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b560 : ¬ v 560 := u2x0 h.g33.c2883 (neg2 b82)
  have b98 : v 98 := u11x1 (d17035 v h) b58 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  have b21 : ¬ v 21 := u5x2 (d14967 v h) (neg2 b98) b208 (neg2 b20) (neg2 b69)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b89 : ¬ v 89 := u5x2 (d10169 v h) b45 (neg2 b347) b559 b560
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  exact u5x5 (d10698 v h) (neg2 b61) b291 b89 b292 (neg2 b287)

theorem d17103 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 373 ∨ v 19 ∨ v 444 ∨ v 477 ∨ v 2 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10307 v h) (neg2 b376) b2 b374 b375 b373

theorem d17104 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 81 ∨ ¬ v 63 ∨ v 36 ∨ ¬ v 8 ∨ v 444 ∨ v 477 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 h.g11.c1008 (neg2 b63)
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b576 : v 576 := u7x0 (d17103 v h) b373 b19 b444 b477 b2 b476
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b88 : v 88 := u10x4 (d13779 v h) b81 b29 (neg2 b27) b263 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b343 : v 343 := u7x3 (d10090 v h) b36 (neg2 b88) b342 (neg2 b341) b345 b346
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b1 : v 1 := u7x0 (d14106 v h) b2 b540 b59 b411 b539 (neg2 b69)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  exact u7x7 (d13696 v h) b11 b3 b2 b540 b373 b539 (neg2 b69)

theorem d17105 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u7x0 (d17102 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b59 : v 59 := u10x0 (d17104 v h) b81 (neg2 b63) b36 (neg2 b8) b444 b477 (neg2 b20) b509 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b373 : v 373 := u7x1 (d17103 v h) b576 b19 b444 b477 b2 b476
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b24 : v 24 := u7x0 (d17063 v h) (neg2 b317) b576 b444 (neg2 b27) b477 b476
  have b414 : ¬ v 414 := u13x5 (d17058 v h) (neg2 b138) (neg2 b317) (neg2 b59) b582 (neg2 b26) b444 b579 (neg2 b94) (neg2 b20) (neg2 b8) (neg2 b18) (neg2 b69)
  have b88 : v 88 := u12x1 (d13757 v h) (neg2 b508) (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b343 : v 343 := u7x3 (d10090 v h) b36 (neg2 b88) b342 (neg2 b341) b345 b346
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  exact u2x2 h.g24.c2165 (neg2 b411) (neg2 b83)

theorem d17106 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ ¬ v 508 ∨ ¬ v 36 ∨ v 5 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b542 : v 542 := u6x2 (d10131 v h) b13 (neg2 b311) b540 b539 (neg2 b84)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d17107 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u7x0 (d17102 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b36 : v 36 := u7x0 (d17105 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b72 : v 72 := u2x0 h.g8.c732 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b576 : ¬ v 576 := u12x0 (d17106 v h) b582 b579 (neg2 b94) (neg2 b508) (neg2 b36) b5 b444 (neg2 b20) (neg2 b7) (neg2 b18) (neg2 b69)
  have b373 : v 373 := u7x1 (d17103 v h) b576 b19 b444 b477 b2 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b30 : ¬ v 30 := u15x0 (d14315 v h) b58 b81 (neg2 b73) (neg2 b72) b21 (neg2 b26) (neg2 b27) (neg2 b8) (neg2 b20) (neg2 b18) b3 b108 (neg2 b6) b258
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b614 : v 614 := u15x0 (d17067 v h) b582 b579 b612 (neg2 b138) b411 (neg2 b59) (neg2 b102) (neg2 b94) b444 b34 (neg2 b20) (neg2 b8) (neg2 b18) (neg2 b69)
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u6x1 (d10129 v h) b5 b542 b540 b539 (neg2 b84)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d17108 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b8 : v 8 := u7x0 (d17102 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u7x0 (d17105 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b508 : ¬ v 508 := u7x0 (d17107 v h) b444 b477 (neg2 b378) (neg2 b20) b509 b476
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b79 : ¬ v 79 := u3x1 h.g16.c1398 (neg2 b289) b19
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b283 : v 283 := u7x4 (d10017 v h) (neg2 b84) b2 (neg2 b281) b286 b282 b285
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b78 : ¬ v 78 := u3x1 h.g15.c1352 (neg2 b283) b4
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b10 : ¬ v 10 := u6x2 (d11097 v h) (neg2 b100) (neg2 b8) b243 (neg2 b173) b81
  exact u5x5 (d10005 v h) (neg2 b99) b10 b243 b242 b241

theorem d17109 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 444 ∨ ¬ v 341 ∨ ¬ v 378 ∨ ¬ v 138 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b8 : v 8 := u3x2 h.g24.c2168 (neg2 b411) (neg2 b378)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b508 : v 508 := u5x4 (d16345 v h) b36 (neg2 b378) b509 (neg2 b341)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  exact u10x10 (d13779 v h) b81 b29 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)

theorem d17110 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b444 : v 444 := u6x0 (d17108 v h) b477 (neg2 b378) (neg2 b20) b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b8 : v 8 := u3x2 h.g24.c2168 (neg2 b411) (neg2 b378)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u9x0 (d17109 v h) (neg2 b444) (neg2 b341) (neg2 b378) (neg2 b138) (neg2 b20) (neg2 b18) b509 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b614 : ¬ v 614 := u7x0 (d12906 v h) b477 b507 b475 b508 b509 b476
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u16x16 (d16877 v h) b35 b243 b5 (neg2 b102) b614 b508 (neg2 b378) b33 (neg2 b8) (neg2 b36) (neg2 b61) b375 (neg2 b20) b252 b509 (neg2 b69)

theorem d17111 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b477 : v 477 := u5x0 (d17110 v h) (neg2 b378) (neg2 b20) b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d17112 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 385 ∨ ¬ v 287 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 5 ∨ v 19 ∨ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b51 : ¬ v 51 := u4x3 h.g5.c484 (neg2 b26) (neg2 b27) (neg2 b50)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b61 : ¬ v 61 := u7x6 (d15325 v h) b19 b550 b578 (neg2 b287) b547 b575
  have b377 : ¬ v 377 := u5x1 (d9716 v h) b59 b390 b5 b389
  exact u2x2 h.g26.c2275 b377 b61

theorem d17113 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 373 ∨ ¬ v 445 ∨ v 36 ∨ ¬ v 8 ∨ ¬ v 477 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b59 : v 59 := u9x0 (d17112 v h) b385 (neg2 b287) (neg2 b26) (neg2 b27) b5 b19 b2 (neg2 b69)
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b612 : ¬ v 612 := u3x0 (d17060 v h) (neg2 b373) (neg2 b508)
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b88 : v 88 := u12x1 (d13757 v h) (neg2 b508) (neg2 b26) (neg2 b27) b263 b21 (neg2 b8) b253 (neg2 b18) (neg2 b20) (neg2 b6) b258
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b24 : v 24 := u11x0 (d12471 v h) (neg2 b445) b576 b548 (neg2 b477) (neg2 b27) b575 b547 (neg2 b365) (neg2 b93) (neg2 b75)
  have b295 : v 295 := u7x3 (d10034 v h) b36 (neg2 b88) b298 (neg2 b293) b297 b294
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b574 : ¬ v 574 := u3x0 h.g34.c3039 (neg2 b365) b16
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d17114 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u5x0 (d17111 v h) (neg2 b378) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b477 : v 477 := u5x0 (d17110 v h) (neg2 b378) (neg2 b20) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b414 : ¬ v 414 := u4x2 h.g41.c3773 (neg2 b138) (neg2 b208) (neg2 b477)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b59 : v 59 := u9x0 (d17112 v h) b385 (neg2 b287) (neg2 b26) (neg2 b27) b5 b19 b2 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : v 373 := u7x1 (d16359 v h) b374 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b508 : ¬ v 508 := u10x0 (d17113 v h) (neg2 b373) (neg2 b445) b36 (neg2 b8) (neg2 b477) (neg2 b20) (neg2 b7) (neg2 b18) (neg2 b69)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  exact u3x3 h.g35.c3099 (neg2 b580) (neg2 b59) b25

theorem d17115 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 35 ∨ ¬ v 36 ∨ v 444 ∨ v 5 ∨ v 19 ∨ ¬ v 477 ∨ v 291 ∨ v 2 ∨ ¬ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b414 : ¬ v 414 := u4x2 h.g41.c3773 (neg2 b138) (neg2 b208) (neg2 b477)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b79 : ¬ v 79 := u3x1 h.g16.c1398 (neg2 b289) b19
  have b59 : v 59 := u9x0 (d17112 v h) b385 (neg2 b287) (neg2 b26) (neg2 b27) b5 b19 b2 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2164 (neg2 b82)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b578 : v 578 := u7x0 (d13191 v h) (neg2 b445) (neg2 b477) (neg2 b27) b575 (neg2 b93) b576
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b542 : v 542 := u6x2 (d10130 v h) (neg2 b281) b2 b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2700 (neg2 b542) (neg2 b359) b13

theorem d17116 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 385 ∨ ¬ v 287 ∨ v 508 ∨ ¬ v 36 ∨ v 444 ∨ v 5 ∨ v 19 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b26 : ¬ v 26 := u9x3 (d17112 v h) b59 b385 (neg2 b287) (neg2 b27) b5 b19 b2 (neg2 b69)
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b323 : v 323 := u2x1 h.g23.c2079 (neg2 b386)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b33 : v 33 := u7x6 (d15166 v h) (neg2 b375) b35 b5 b443 b508 b444
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  exact u4x4 (d10605 v h) b3 b413 b60 (neg2 b323)

theorem d17117 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u5x0 (d17111 v h) (neg2 b378) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b477 : v 477 := u5x0 (d17110 v h) (neg2 b378) (neg2 b20) b509 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u6x0 (d17114 v h) b444 (neg2 b378) (neg2 b20) b509 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u11x0 (d17115 v h) b35 (neg2 b36) b444 b5 b19 (neg2 b477) b291 b2 (neg2 b7) b476
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b59 : v 59 := u12x0 (d17116 v h) b385 (neg2 b287) b508 (neg2 b36) b444 b5 b19 (neg2 b8) (neg2 b477) b2 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b3 : v 3 := u8x0 (d17072 v h) (neg2 b59) b414 (neg2 b347) b4 (neg2 b20) (neg2 b8) (neg2 b69)
  have b614 : ¬ v 614 := u12x0 (d17089 v h) b548 b576 (neg2 b75) b444 b508 b507 (neg2 b36) (neg2 b477) (neg2 b20) b509 (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d17118 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 343 ∨ v 325 ∨ v 295 ∨ v 81 ∨ ¬ v 3 ∨ v 80 ∨ v 79 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 477 ∨ v 2 ∨ ¬ v 20 ∨ ¬ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b88 : ¬ v 88 := u11x0 (d6435 v h) (neg2 b102) (neg2 b94) b36 b295 b343 b28 b342 b294 b475 b476
  have b87 : ¬ v 87 := u12x0 (d6618 v h) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b100 : ¬ v 100 := u11x0 (d16846 v h) (neg2 b7) (neg2 b8) b81 b253 b248 b243 (neg2 b61) (neg2 b20) b252 (neg2 b69)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b328 : v 328 := u7x2 (d10064 v h) (neg2 b84) b1 b325 b324 b327 (neg2 b323)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b33 : v 33 := u3x2 h.g19.c1703 (neg2 b328) (neg2 b102)
  exact u4x4 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d17119 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u5x0 (d17110 v h) (neg2 b378) (neg2 b20) b509 b476
  have b8 : v 8 := u5x0 (d17111 v h) (neg2 b378) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b444 : v 444 := u5x0 (d17117 v h) (neg2 b378) (neg2 b20) b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b80 : ¬ v 80 := u2x1 h.g24.c2162 (neg2 b411)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b36 : v 36 := u15x0 (d17118 v h) b343 b325 b295 b81 (neg2 b3) b80 b79 (neg2 b61) (neg2 b8) (neg2 b477) b2 (neg2 b20) (neg2 b7) b476
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u7x7 (d16359 v h) b374 b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)

theorem d17120 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b378 : ¬ v 378 := u4x0 (d17119 v h) (neg2 b20) b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b85 : ¬ v 85 := u11x10 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475
  have b157 : v 157 := u11x9 (d13958 v h) b78 (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b142
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d17121 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 580 ∨ v 28 ∨ v 508 ∨ ¬ v 27 ∨ v 36 ∨ v 5 ∨ v 337 ∨ v 289 ∨ v 343 ∨ v 342 ∨ v 336 ∨ v 288 ∨ v 291 ∨ v 339 ∨ v 2 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b507 : v 507 := u5x4 (d10124 v h) b36 (neg2 b341) b509 b508
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b444 : v 444 := u12x2 (d14086 v h) b35 (neg2 b102) b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b275 : ¬ v 275 := u5x1 (d10483 v h) b25 b582 (neg2 b94) b580
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d17122 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 36 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b378 : ¬ v 378 := u4x0 (d17119 v h) (neg2 b20) b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u4x0 (d17120 v h) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b341 : ¬ v 341 := u18x0 (d17121 v h) b580 b28 b508 (neg2 b27) b36 b5 b337 b289 b343 b342 b336 b288 b291 b339 b2 b509 (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : v 35 := u12x0 (d14086 v h) (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b59 : v 59 := u9x0 (d17112 v h) b385 (neg2 b287) (neg2 b26) (neg2 b27) b5 b19 b2 (neg2 b69)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b33 : v 33 := u12x7 (d13257 v h) (neg2 b59) b443 b575 b509 (neg2 b208) b36 b476 (neg2 b173) b576 b444 (neg2 b102)
  exact u4x4 h.g6.c508 (neg2 b33) (neg2 b37) (neg2 b41) (neg2 b45)

theorem d17123 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u4x0 (d17120 v h) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b378 : ¬ v 378 := u4x0 (d17119 v h) (neg2 b20) b509 b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b341 : ¬ v 341 := u18x0 (d17121 v h) b580 b28 b508 (neg2 b27) b36 b5 b337 b289 b343 b342 b336 b288 b291 b339 b2 b509 (neg2 b69)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b444 : v 444 := u5x0 (d17122 v h) b36 (neg2 b20) b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b3 : ¬ v 3 := u15x5 (d17118 v h) b36 b343 b325 b295 b81 b80 b79 (neg2 b61) (neg2 b8) (neg2 b477) b2 (neg2 b20) (neg2 b7) b476
  exact u2x2 (d8448 v h) (neg2 b411) b3

theorem d17124 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b378 : ¬ v 378 := u4x0 (d17119 v h) (neg2 b20) b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b8 : v 8 := u4x0 (d17120 v h) (neg2 b20) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u4x0 (d17123 v h) (neg2 b20) b509 b476
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b444 : v 444 := u12x2 (d14086 v h) b35 (neg2 b102) b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  exact u2x2 h.g33.c2950 b381 b65

theorem d17125 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 351 ∨ v 285 ∨ v 373 ∨ v 348 ∨ v 282 ∨ v 286 ∨ v 374 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 347 ∨ v 352 ∨ ¬ v 7 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b89 : v 89 := u6x0 (d10014 v h) (neg2 b281) b286 b283 b282 b285
  have b9 : v 9 := u7x0 (d10092 v h) (neg2 b84) b352 (neg2 b347) b349 b351 b348
  have b45 : v 45 := u7x1 (d10093 v h) (neg2 b89) b352 (neg2 b347) b349 b351 b348
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d17126 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 285 ∨ ¬ v 92 ∨ v 373 ∨ v 34 ∨ ¬ v 281 ∨ ¬ v 44 ∨ ¬ v 413 ∨ v 477 ∨ v 444 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b375 : v 375 := u14x0 (d17125 v h) b351 b285 b373 b348 b282 b286 b374 (neg2 b281) (neg2 b44) (neg2 b347) b352 (neg2 b7) (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b3 : ¬ v 3 := u8x1 (d15981 v h) (neg2 b323) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  exact u2x2 h.g25.c2204 (neg2 b417) b41

theorem d17127 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 340 ∨ v 292 ∨ v 291 ∨ v 339 ∨ v 59 ∨ v 336 ∨ v 288 ∨ ¬ v 2 ∨ ¬ v 341 ∨ v 444 ∨ ¬ v 378 ∨ v 398 ∨ v 508 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b61 : ¬ v 61 := u11x0 (d14075 v h) b336 b288 b444 b291 b339 b443 b340 b292 b5 (neg2 b84)
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b375 : v 375 := u4x2 (d10296 v h) (neg2 b82) b374 b373
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b21 : v 21 := u10x3 (d16669 v h) (neg2 b341) b61 (neg2 b375) b508 b20 b507 (neg2 b379) b443 (neg2 b378)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17128 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 2 ∨ v 477 ∨ v 444 ∨ ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : v 612 := u5x3 (d10278 v h) (neg2 b281) b34 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : ¬ v 137 := u9x6 (d13272 v h) b8 (neg2 b341) b373 b374 b345 b346 b342 (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b27 : ¬ v 27 := u12x0 (d17126 v h) b285 (neg2 b92) b373 b34 (neg2 b281) (neg2 b44) (neg2 b413) b477 b444 b509 b476
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b5 : v 5 := u17x0 (d17127 v h) b340 b292 b291 b339 b59 b336 b288 (neg2 b2) (neg2 b341) b444 (neg2 b378) b398 b508 b20 (neg2 b18) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b576 : v 576 := u8x3 (d5982 v h) (neg2 b341) b20 (neg2 b93) b444 b443 b575 b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  have b63 : v 63 := u9x0 (d16060 v h) (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)
  have b21 : ¬ v 21 := u8x3 (d14326 v h) (neg2 b2) b81 (neg2 b24) (neg2 b57) b248 (neg2 b18) b247
  exact u9x9 (d13890 v h) (neg2 b63) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)

theorem d17129 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 413 ∨ ¬ v 445 ∨ v 578 ∨ v 444 ∨ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17130 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 444 ∨ ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b576 : v 576 := u7x0 (d17129 v h) (neg2 b413) (neg2 b445) b578 b444 b20 b476
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : ¬ v 2 := u8x1 (d17128 v h) b59 b477 b444 (neg2 b378) b8 b509 b476
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b45 : ¬ v 45 := u5x1 (d16062 v h) (neg2 b375) (neg2 b347) (neg2 b44) (neg2 b341)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  exact u5x5 (d10698 v h) (neg2 b61) b291 b89 b292 (neg2 b287)

theorem d17131 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b477 : v 477 := u6x0 (d17130 v h) b444 (neg2 b378) b8 b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b77 : v 77 := u2x0 h.g18.c1658 (neg2 b65)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52) (neg2 b55)

theorem d17132 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : v 444 := u5x0 (d17131 v h) (neg2 b378) b8 b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b586 : ¬ v 586 := u7x0 (d15556 v h) b509 b477 b475 b508 b507 b476
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  exact u19x19 (d17051 v h) b34 (neg2 b61) b583 (neg2 b377) (neg2 b380) b78 b79 (neg2 b281) (neg2 b44) b586 b614 b159 (neg2 b102) (neg2 b36) b508 b507 b199 b509 (neg2 b69)

theorem d17133 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u4x0 (d17132 v h) b8 b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b85 : ¬ v 85 := u11x10 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b293 : ¬ v 293 := u11x0 (d12705 v h) (neg2 b19) b508 b576 b444 b507 b443 b575 b509 b20 (neg2 b93)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b578 : ¬ v 578 := u3x0 h.g35.c3077 (neg2 b341) b20
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b90 : v 90 := u6x0 (d10084 v h) b342 b343 (neg2 b341) b345 b346
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u7x1 (d17129 v h) b576 (neg2 b445) b578 b444 b20 b476
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b292 : v 292 := u7x2 (d10027 v h) b51 (neg2 b90) b291 b289 b288 (neg2 b287)
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b9 : v 9 := u7x0 (d10092 v h) (neg2 b84) b352 (neg2 b347) b349 b351 b348
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d17134 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 414 ∨ ¬ v 287 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u7x0 (d14743 v h) (neg2 b8) (neg2 b378) b192 b20 b6 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d17135 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 375 ∨ ¬ v 6 ∨ v 374 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b75 : v 75 := u3x0 (d8150 v h) b374 b375
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b294 : ¬ v 294 := u3x0 h.g16.c1435 (neg2 b73) b20
  have b342 : ¬ v 342 := u3x0 h.g20.c1807 (neg2 b73) b20
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d17136 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 612 ∨ ¬ v 6 ∨ v 414 ∨ v 374 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b373 : v 373 := u6x0 (d17135 v h) b375 (neg2 b6) b374 b509 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d17137 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 477 ∨ v 444 ∨ ¬ v 378 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b6 : v 6 := u7x0 (d17134 v h) b414 (neg2 b287) (neg2 b378) (neg2 b8) b20 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b137 : ¬ v 137 := u7x0 (d17136 v h) (neg2 b612) (neg2 b6) b414 b374 b509 b476
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b59 : v 59 := u17x5 (d17127 v h) b5 b340 b292 b291 b339 b336 b288 (neg2 b2) (neg2 b341) b444 (neg2 b378) b398 b508 b20 (neg2 b18) (neg2 b69)
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d17138 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 444 ∨ ¬ v 378 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u9x3 (d12646 v h) b475 b477 b476 b509 (neg2 b29) b207 b208 b206
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b445 : v 445 := u5x2 (d10346 v h) (neg2 b341) b20 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b2 : ¬ v 2 := u6x0 (d17137 v h) b477 b444 (neg2 b378) b509 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b33 : ¬ v 33 := u4x0 h.g6.c507 (neg2 b36) (neg2 b41) (neg2 b44)
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : v 373 := u4x3 (d10296 v h) (neg2 b82) b374 b375
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d17139 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 378 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b477 : v 477 := u5x0 (d17138 v h) b444 (neg2 b378) b509 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b576 : v 576 := u11x0 (d12765 v h) b444 (neg2 b293) b508 b476 (neg2 b378) b509 b475 b507 b20 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  exact u10x10 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177

theorem d17140 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 614 ∨ ¬ v 61 ∨ ¬ v 8 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 508 ∨ v 507 ∨ v 184 ∨ ¬ v 7 ∨ v 509 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b445 : v 445 := u11x1 (d17019 v h) (neg2 b5) (neg2 b72) (neg2 b7) (neg2 b8) (neg2 b36) b508 b507 b184 b509 (neg2 b69)
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d17141 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 444 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 100 ∨ ¬ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b6 : v 6 := u10x8 (d14777 v h) b79 (neg2 b57) (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b177
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d17142 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b444 : v 444 := u4x0 (d17139 v h) (neg2 b378) b509 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b5 : v 5 := u7x0 (d17141 v h) (neg2 b444) (neg2 b8) (neg2 b36) b100 (neg2 b7) (neg2 b69)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b445 : v 445 := u11x1 (d17019 v h) (neg2 b5) (neg2 b72) (neg2 b7) (neg2 b8) (neg2 b36) b508 b507 b184 b509 (neg2 b69)
  have b614 : v 614 := u12x1 (d17140 v h) (neg2 b5) (neg2 b61) (neg2 b8) (neg2 b102) (neg2 b36) b508 b507 b184 (neg2 b7) b509 (neg2 b69)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u5x2 (d12463 v h) b508 b507 b509 (neg2 b614)
  exact u7x7 (d17134 v h) b6 b414 (neg2 b287) (neg2 b378) (neg2 b8) b20 (neg2 b69)

theorem d17143 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 19 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 79 ∨ ¬ v 8 ∨ v 100 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b5 : v 5 := u10x3 (d14777 v h) b79 (neg2 b57) (neg2 b72) (neg2 b7) (neg2 b8) b100 b182 b6 b177
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  exact u3x3 (d11352 v h) (neg2 b69) b138 b2

theorem d17144 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : v 18 := u3x0 (d17020 v h) b509 b476
  have b7 : v 7 := u3x0 (d17101 v h) b509 b476
  have b20 : ¬ v 20 := u3x0 (d17124 v h) b509 b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b8 : v 8 := u3x0 (d17133 v h) b509 b476
  have b378 : ¬ v 378 := u3x0 (d17142 v h) b509 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b6 : v 6 := u10x0 (d17143 v h) (neg2 b19) (neg2 b72) (neg2 b57) b79 (neg2 b8) b100 (neg2 b7) (neg2 b18) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d17145 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b75 : v 75 := u2x0 h.g13.c1146 (neg2 b63)
  have b342 : ¬ v 342 := u2x0 h.g20.c1801 (neg2 b63)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b323 : ¬ v 323 := u8x0 (d15981 v h) (neg2 b3) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  exact u5x5 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397 b398

theorem d17146 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 508 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u6x0 (d17145 v h) (neg2 b508) b444 (neg2 b378) b8 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b323 : ¬ v 323 := u8x0 (d15981 v h) (neg2 b3) (neg2 b27) b17 b444 (neg2 b413) b477 b476
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u14x6 (d16812 v h) (neg2 b508) b345 (neg2 b27) (neg2 b281) (neg2 b44) b411 b8 (neg2 b36) b444 b398 (neg2 b20) b18 b476
  have b61 : ¬ v 61 := u9x4 (d16862 v h) (neg2 b508) (neg2 b378) b8 (neg2 b36) b477 (neg2 b20) b18 b476
  exact u10x10 (d16807 v h) (neg2 b508) b5 b8 (neg2 b36) b61 b323 b426 (neg2 b20) b18 b476

theorem d17147 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b208 : v 208 := u6x3 (d10511 v h) b476 b475 (neg2 b508) b207 b206
  have b243 : ¬ v 243 := u5x2 (d10494 v h) b476 b475 (neg2 b508) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : v 36 := u6x0 (d17145 v h) (neg2 b508) b444 (neg2 b378) b8 b476
  have b477 : v 477 := u7x0 (d17146 v h) (neg2 b508) b444 (neg2 b378) (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b445 : v 445 := u7x1 (d15449 v h) (neg2 b173) (neg2 b508) (neg2 b477) b443 b444 b476
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d17149 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 612 ∨ v 58 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : v 33 := u8x6 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) (neg2 b34)
  have b15 : v 15 := u10x1 (d12530 v h) (neg2 b612) (neg2 b34) b62 b475 (neg2 b173) (neg2 b2) (neg2 b20) (neg2 b18) (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d17150 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 444 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u6x0 (d17147 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b62 : ¬ v 62 := u4x1 (d17093 v h) b36 b7 b476
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b18 : ¬ v 18 := u11x0 (d17149 v h) (neg2 b612) b58 (neg2 b85) (neg2 b2) (neg2 b34) b62 (neg2 b378) (neg2 b20) b8 b476
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b33 : v 33 := u9x1 (d13513 v h) b508 b36 (neg2 b378) b7 b476 b475 b507 b59
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  exact u7x7 (d13608 v h) b13 (neg2 b65) b7 b62 b1 b475 (neg2 b84)

theorem d17151 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 444 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u7x0 (d17150 v h) b444 b7 (neg2 b378) (neg2 b20) b8 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b76 : v 76 := u2x0 h.g14.c1286 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b276 : ¬ v 276 := u2x0 h.g15.c1296 (neg2 b65)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b98 : v 98 := u11x1 (d17035 v h) b58 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b346 : ¬ v 346 := u3x0 h.g20.c1834 (neg2 b98) b7
  have b298 : ¬ v 298 := u3x0 h.g16.c1462 (neg2 b98) b7
  have b343 : v 343 := u6x1 (d17040 v h) (neg2 b98) b342 (neg2 b341) b7 (neg2 b69)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b379 : v 379 := u7x1 (d10537 v h) b7 (neg2 b341) b58 b70 b346 b345
  have b62 : ¬ v 62 := u11x0 (d14533 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b280 : ¬ v 280 := u3x0 h.g15.c1327 (neg2 b98) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1311 (neg2 b83) b49
  exact u8x8 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277

theorem d17152 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 477 ∨ ¬ v 36 ∨ v 444 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b576 : v 576 := u8x2 (d15455 v h) (neg2 b329) (neg2 b93) (neg2 b477) b443 b575 b444 b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  exact u3x3 h.g31.c2725 (neg2 b544) (neg2 b65) b14

theorem d17153 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 281 ∨ v 50 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 414 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b619 : ¬ v 619 := u3x0 h.g39.c3512 (neg2 b376) b50
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b377 : ¬ v 377 := u8x1 (d14895 v h) b281 (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b104 : ¬ v 104 := u5x2 (d8959 v h) b51 b619 (neg2 b61) (neg2 b287)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d17154 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ v 614 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 36 ∨ v 444 ∨ v 7 ∨ ¬ v 378 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b243 : ¬ v 243 := u6x3 (d10353 v h) b445 b443 b444 (neg2 b509) (neg2 b173)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  exact u2x2 h.g26.c2333 (neg2 b450) b49

theorem d17155 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b508 : ¬ v 508 := u6x0 (d17147 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b36 : v 36 := u7x0 (d17150 v h) b444 b7 (neg2 b378) (neg2 b20) b8 b476
  have b477 : v 477 := u7x0 (d17151 v h) b444 b7 (neg2 b378) (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b18 : v 18 := u8x0 (d17152 v h) (neg2 b477) (neg2 b36) b444 b7 (neg2 b378) b8 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b6 : v 6 := u11x0 (d17153 v h) b281 b50 (neg2 b329) (neg2 b52) (neg2 b414) (neg2 b36) b444 (neg2 b378) b8 b476
  have b287 : v 287 := u9x0 (d17154 v h) b614 (neg2 b52) (neg2 b477) (neg2 b36) b444 b7 (neg2 b378) b476
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b81 : ¬ v 81 := u7x1 (d10534 v h) (neg2 b299) b37 b241 b614 b242 b586
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  exact u8x8 (d16417 v h) b323 (neg2 b52) b393 (neg2 b53) (neg2 b299) (neg2 b379) (neg2 b378) b59

theorem d17156 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 373 ∨ ¬ v 61 ∨ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b540 : v 540 := u11x6 (d12619 v h) b476 b7 b475 b477 (neg2 b509) b345 b373 b346 b342 (neg2 b84)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  exact u3x3 h.g31.c2722 (neg2 b544) (neg2 b61) b6

theorem d17157 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u6x0 (d17155 v h) b7 (neg2 b378) (neg2 b20) b8 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b36 : v 36 := u9x0 (d17156 v h) (neg2 b85) (neg2 b2) b373 (neg2 b61) b7 (neg2 b378) b8 b476
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b76 : v 76 := u2x0 h.g14.c1282 (neg2 b61)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b58 : ¬ v 58 := u6x0 (d17036 v h) (neg2 b413) (neg2 b378) (neg2 b341) b7 b476
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b98 : v 98 := u11x1 (d17035 v h) b58 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b44) (neg2 b36) (neg2 b20) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b596 : v 596 := u11x0 (d13132 v h) (neg2 b98) b1 b373 b297 b475 (neg2 b378) b476 b7 b294 (neg2 b84)
  have b540 : v 540 := u8x3 (d12363 v h) b1 b475 b7 b373 b476 (neg2 b378) (neg2 b84)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b66 : v 66 := u2x1 h.g37.c3271 (neg2 b596)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b16 : v 16 := u3x2 h.g31.c2726 (neg2 b544) (neg2 b66)
  exact u5x5 (d12086 v h) (neg2 b540) (neg2 b6) (neg2 b61) (neg2 b66) (neg2 b16)

theorem d17158 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 375 ∨ ¬ v 293 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b546 : v 546 := u6x2 (d10136 v h) b8 (neg2 b293) b544 b543 (neg2 b85)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d17159 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 414 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g25.c2197 (neg2 b414) (neg2 b365)
  have b15 : v 15 := u3x2 h.g23.c2071 (neg2 b375) (neg2 b365)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d17160 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b444 : v 444 := u6x0 (d17155 v h) b7 (neg2 b378) (neg2 b20) b8 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b36 : v 36 := u9x0 (d17156 v h) (neg2 b85) (neg2 b2) b373 (neg2 b61) b7 (neg2 b378) b8 b476
  have b477 : v 477 := u6x0 (d17157 v h) b7 (neg2 b378) (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b375 : v 375 := u5x3 (d16945 v h) b7 b373 (neg2 b378) (neg2 b293)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b544 : v 544 := u8x0 (d17158 v h) (neg2 b375) (neg2 b293) (neg2 b85) (neg2 b2) (neg2 b378) b8 b476
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b63 : ¬ v 63 := u5x0 (d13514 v h) (neg2 b544) (neg2 b540) (neg2 b6) (neg2 b5)
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b365 : ¬ v 365 := u5x0 (d17159 v h) (neg2 b6) (neg2 b5) (neg2 b414) (neg2 b375)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b21 : v 21 := u8x1 (d15369 v h) (neg2 b93) (neg2 b477) b578 b614 (neg2 b509) b575 (neg2 b444)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b583 : v 583 := u9x6 (d15712 v h) (neg2 b64) b38 b614 b586 (neg2 b299) b37 b242 b241
  exact u3x3 h.g36.c3135 (neg2 b583) (neg2 b379) b37

theorem d17161 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b508 : ¬ v 508 := u6x0 (d17147 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b7 : v 7 := u5x0 (d17160 v h) (neg2 b378) (neg2 b20) b8 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b374 : v 374 := u9x3 (d13272 v h) b8 (neg2 b341) b373 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b61 : v 61 := u10x0 (d15640 v h) b17 b4 (neg2 b34) (neg2 b281) b546 b449 b543 (neg2 b33) b18
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d17162 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d17163 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b7 : v 7 := u5x0 (d17160 v h) (neg2 b378) (neg2 b20) b8 b476
  have b36 : v 36 := u6x0 (d17161 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b477 : v 477 := u6x0 (d17162 v h) (neg2 b36) (neg2 b7) (neg2 b378) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  exact u11x11 (d17153 v h) b6 b281 b50 (neg2 b329) (neg2 b52) (neg2 b414) (neg2 b36) b444 (neg2 b378) b8 b476

theorem d17164 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 329 ∨ ¬ v 52 ∨ ¬ v 477 ∨ ¬ v 36 ∨ v 444 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b576 : v 576 := u8x2 (d15455 v h) (neg2 b329) (neg2 b93) (neg2 b477) b443 b575 b444 b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d17165 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 607 ∨ ¬ v 379 ∨ v 579 ∨ v 507 ∨ ¬ v 335 ∨ v 323 ∨ ¬ v 18 ∨ v 375 ∨ ¬ v 6 ∨ ¬ v 414 ∨ ¬ v 426 ∨ ¬ v 29 ∨ ¬ v 293 ∨ v 508 ∨ ¬ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b426 : v 426 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : ¬ v 21 := u9x5 (d16391 v h) (neg2 b426) b397 (neg2 b379) (neg2 b378) b59 (neg2 b293) (neg2 b20) (neg2 b18)
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b53 : ¬ v 53 := u8x3 (d16417 v h) b323 (neg2 b52) b393 (neg2 b299) (neg2 b379) (neg2 b378) b59
  have b10 : v 10 := u11x0 (d16266 v h) (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b373 b60
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  exact u9x9 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b61) (neg2 b293) b607 b579

theorem d17166 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u5x0 (d17160 v h) (neg2 b378) (neg2 b20) b8 b476
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b508 : ¬ v 508 := u6x0 (d17147 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b36 : v 36 := u6x0 (d17161 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b477 : v 477 := u6x0 (d17162 v h) (neg2 b36) (neg2 b7) (neg2 b378) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b6 : v 6 := u6x0 (d17163 v h) b444 (neg2 b378) (neg2 b20) b8 b476
  have b2 : ¬ v 2 := u9x0 (d17164 v h) (neg2 b329) (neg2 b52) (neg2 b477) (neg2 b36) b444 (neg2 b7) (neg2 b20) b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b539 : ¬ v 539 := u3x0 h.g30.c2671 (neg2 b376) b2
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b542 : ¬ v 542 := u3x0 h.g31.c2696 (neg2 b329) b2
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b208 : ¬ v 208 := u4x1 h.g41.c3773 (neg2 b138) (neg2 b414) (neg2 b477)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b330 : ¬ v 330 := u2x0 h.g19.c1714 (neg2 b66)
  have b331 : v 331 := u7x3 (d10073 v h) (neg2 b84) b2 b334 (neg2 b329) b333 b330
  have b83 : v 83 := u2x1 h.g19.c1721 (neg2 b331)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b59 : v 59 := u19x0 (d17165 v h) b607 (neg2 b379) b579 b507 (neg2 b335) b323 (neg2 b18) b375 (neg2 b6) (neg2 b414) (neg2 b426) (neg2 b29) (neg2 b293) b508 (neg2 b7) (neg2 b378) (neg2 b20) b476
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b305 : v 305 := u5x2 (d11868 v h) b1 b542 (neg2 b84) (neg2 b59)
  have b9 : v 9 := u6x0 (d10133 v h) (neg2 b299) b542 b540 b539 (neg2 b84)
  have b10 : ¬ v 10 := u9x2 (d15856 v h) (neg2 b305) (neg2 b509) b433 (neg2 b36) (neg2 b380) (neg2 b52) (neg2 b477) b60
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  exact u2x2 h.g25.c2240 (neg2 b430) b53

theorem d17167 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 373 ∨ v 342 ∨ v 294 ∨ v 276 ∨ ¬ v 7 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b343 : v 343 := u7x3 (d10088 v h) b8 (neg2 b85) b342 (neg2 b341) b345 b346
  have b374 : v 374 := u9x3 (d13272 v h) b8 (neg2 b341) b373 b345 b346 (neg2 b137) b342 (neg2 b69)
  have b62 : ¬ v 62 := u11x0 (d14533 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b49 : ¬ v 49 := u11x0 (d15707 v h) b62 (neg2 b9) (neg2 b2) (neg2 b34) (neg2 b3) (neg2 b425) (neg2 b10) (neg2 b379) (neg2 b376) (neg2 b33)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b277 : ¬ v 277 := u3x0 h.g15.c1311 (neg2 b83) b49
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 (d10007 v h) b89 b280 b277 b276 b279 (neg2 b275)

theorem d17168 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b7 : v 7 := u5x0 (d17160 v h) (neg2 b378) (neg2 b20) b8 b476
  have b444 : v 444 := u5x0 (d17166 v h) (neg2 b378) (neg2 b20) b8 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b36 : v 36 := u11x0 (d17167 v h) (neg2 b2) (neg2 b137) b373 b342 b294 b276 (neg2 b7) (neg2 b378) b8 b476
  have b477 : v 477 := u6x0 (d17162 v h) (neg2 b36) (neg2 b7) (neg2 b378) b8 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b21 : v 21 := u8x1 (d15369 v h) (neg2 b93) (neg2 b477) b578 b614 (neg2 b509) b575 (neg2 b444)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b63 : ¬ v 63 := u7x1 (d15375 v h) b37 (neg2 b299) b614 b586 (neg2 b75) b583
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d17169 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 7 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b34 : v 34 := u7x1 (d17044 v h) b378 (neg2 b36) (neg2 b20) b8 b7 b476
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b98 : ¬ v 98 := u6x0 (d17040 v h) b343 b342 (neg2 b341) b7 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b33 : v 33 := u9x7 (d15098 v h) b58 b123 b114 b124 (neg2 b36) (neg2 b20) (neg2 b62) (neg2 b69)
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b539 : v 539 := u5x3 (d10127 v h) b305 b542 b540 (neg2 b84)
  exact u2x2 (d8414 v h) (neg2 b539) b1

theorem d17170 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 102 ∨ ¬ v 61 ∨ v 98 ∨ v 7 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b34 : v 34 := u7x1 (d17044 v h) b378 (neg2 b36) (neg2 b20) b8 b7 b476
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b91 : ¬ v 91 := u3x1 h.g16.c1455 (neg2 b297) b7
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b303 : v 303 := u6x4 (d10035 v h) b89 (neg2 b299) b301 b300 b304
  have b21 : v 21 := u3x2 h.g17.c1502 (neg2 b303) (neg2 b93)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b25 : v 25 := u12x9 (d14447 v h) b78 b58 b99 b243 (neg2 b29) (neg2 b21) b118 b18 (neg2 b61) b92 (neg2 b69)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d17171 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 98 ∨ ¬ v 477 ∨ ¬ v 36 ∨ v 7 ∨ v 444 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ v 58 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b445 : v 445 := u6x0 (d10351 v h) b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b35 : ¬ v 35 := u15x7 (d13431 v h) b98 b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)
  exact u3x3 h.g29.c2563 (neg2 b509) (neg2 b287) b35

theorem d17172 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 6 ∨ v 7 ∨ v 444 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b375 : ¬ v 375 := u4x0 (d12480 v h) (neg2 b137) (neg2 b69) b414
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b98 : ¬ v 98 := u7x1 (d16961 v h) b7 b373 b294 b375 (neg2 b293) (neg2 b69)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b208 : ¬ v 208 := u12x0 (d17171 v h) b98 (neg2 b477) (neg2 b36) b7 b444 (neg2 b75) (neg2 b74) (neg2 b73) b58 (neg2 b20) b476
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : ¬ v 102 := u8x1 (d17170 v h) b208 (neg2 b61) b98 b7 (neg2 b20) b8 b476
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d17173 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 ∨ v 444 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b34 : v 34 := u7x1 (d17044 v h) b378 (neg2 b36) (neg2 b20) b8 b7 b476
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : v 414 := u7x0 (d17172 v h) b6 b7 b444 (neg2 b20) b8 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  exact u3x3 h.g16.c1418 (neg2 b292) (neg2 b99) b6

theorem d17174 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 7 ∨ v 444 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u6x0 (d17173 v h) b7 b444 (neg2 b20) b8 b476
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b98 : ¬ v 98 := u7x1 (d16961 v h) b7 b373 b294 b375 (neg2 b293) (neg2 b69)
  have b208 : ¬ v 208 := u12x0 (d17171 v h) b98 (neg2 b477) (neg2 b36) b7 b444 (neg2 b75) (neg2 b74) (neg2 b73) b58 (neg2 b20) b476
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b61 : ¬ v 61 := u8x2 (d17170 v h) b208 (neg2 b102) b98 b7 (neg2 b20) b8 b476
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b94 : ¬ v 94 := u11x1 (d13829 v h) b378 b7 b243 b8 b252 b217 (neg2 b2) (neg2 b5) (neg2 b6) (neg2 b69)
  exact u10x10 (d13592 v h) b94 b8 b7 (neg2 b72) (neg2 b57) b80 b217 (neg2 b6) (neg2 b5) b212

theorem d17175 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 444 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b34 : v 34 := u7x1 (d17044 v h) b378 (neg2 b36) (neg2 b20) b8 b7 b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b6 : v 6 := u6x0 (d17173 v h) b7 b444 (neg2 b20) b8 b476
  have b375 : v 375 := u6x0 (d17174 v h) b7 b444 (neg2 b20) b8 b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b123 : ¬ v 123 := u9x0 (d15142 v h) (neg2 b27) (neg2 b6) b81 b10 (neg2 b29) (neg2 b62) b252 (neg2 b69)
  have b208 : v 208 := u5x2 (d10320 v h) (neg2 b99) b8 b207 b206
  exact u15x15 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b33 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)

theorem d17176 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 62 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u11x11 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)

theorem d17177 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u4x0 (d17176 v h) (neg2 b62) b8 b476
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b509 : v 509 := u2x0 (d17144 v h) b476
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
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : v 149 := u12x2 (d14035 v h) (neg2 b36) b159 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d17178 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u4x0 (d17176 v h) (neg2 b62) b8 b476
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b477 : v 477 := u5x0 (d17177 v h) (neg2 b7) (neg2 b20) b8 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b18 : v 18 := u12x10 (d17001 v h) b378 b342 b294 (neg2 b75) (neg2 b73) (neg2 b7) b8 (neg2 b36) (neg2 b293) (neg2 b20) b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b157 : v 157 := u11x9 (d13958 v h) b78 (neg2 b75) (neg2 b57) b2 b34 (neg2 b7) b159 b144 (neg2 b36) b142
  have b85 : ¬ v 85 := u7x1 (d10032 v h) b8 b298 b295 (neg2 b293) b297 b294
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d17179 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u4x0 (d17178 v h) (neg2 b20) b8 b476
  have b444 : v 444 := u5x1 (d17175 v h) b7 (neg2 b20) b8 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u8x8 (d17170 v h) b208 (neg2 b102) (neg2 b61) b98 b7 (neg2 b20) b8 b476

theorem d17180 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 614 ∨ ¬ v 304 ∨ ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 477 ∨ ¬ v 509 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : v 304 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  exact u3x3 h.g39.c3439 (neg2 b612) (neg2 b61) b35

theorem d17181 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u4x0 (d17168 v h) (neg2 b20) b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b36 : v 36 := u4x0 (d17176 v h) (neg2 b62) b8 b476
  have b7 : ¬ v 7 := u4x0 (d17178 v h) (neg2 b20) b8 b476
  have b34 : v 34 := u7x1 (d17044 v h) b378 (neg2 b36) (neg2 b20) b8 b7 b476
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b92 : ¬ v 92 := u7x2 (d13946 v h) (neg2 b62) b7 b475 b8 b476 (neg2 b69)
  have b477 : v 477 := u5x0 (d17169 v h) b7 (neg2 b20) b8 b476
  have b444 : v 444 := u5x1 (d17175 v h) b7 (neg2 b20) b8 b476
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b208 : v 208 := u4x0 (d17179 v h) (neg2 b20) b8 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b33 : v 33 := u15x9 (d14607 v h) (neg2 b208) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b99 : ¬ v 99 := u12x0 (d13917 v h) b297 b345 b343 b342 b295 b294 b7 b475 b8 b476 (neg2 b84)
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b44 : ¬ v 44 := u11x7 (d17035 v h) b58 b98 b91 (neg2 b75) (neg2 b73) (neg2 b76) b124 (neg2 b36) (neg2 b20) (neg2 b69)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b96 : ¬ v 96 := u3x1 h.g12.c1048 (neg2 b208) b44
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b304 : v 304 := u6x5 (d10035 v h) b89 (neg2 b299) b301 b300 b303
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b102 : ¬ v 102 := u7x0 (d17180 v h) b614 (neg2 b304) (neg2 b27) (neg2 b61) (neg2 b477) (neg2 b509)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  exact u14x14 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148

theorem d17182 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 414 ∨ v 7 ∨ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17183 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b444 : v 444 := u5x0 (d17182 v h) (neg2 b414) b7 b20 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b375 : v 375 := u8x1 (d12839 v h) b7 (neg2 b293) b373 b298 b297 b294 (neg2 b84)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b544 : v 544 := u8x0 (d17158 v h) (neg2 b375) (neg2 b293) (neg2 b85) (neg2 b2) (neg2 b378) b8 b476
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b19 : v 19 := u7x0 (d15864 v h) b20 (neg2 b61) b550 b578 (neg2 b293) (neg2 b378)
  have b18 : v 18 := u8x3 (d13721 v h) b8 b62 b7 b20 (neg2 b5) (neg2 b6) (neg2 b69)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d17184 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 85 ∨ ¬ v 66 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 52 ∨ ¬ v 414 ∨ v 375 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b607 : ¬ v 607 := u2x0 h.g38.c3385 (neg2 b82)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b373 : v 373 := u11x9 (d16266 v h) b10 (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b60
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b28 : ¬ v 28 := u4x0 h.g5.c495 (neg2 b29) (neg2 b52) (neg2 b53)
  exact u11x11 (d6116 v h) b24 b475 b607 b28 b575 b20 (neg2 b101) (neg2 b93) b576 b476 b608

theorem d17185 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b18 : v 18 := u5x1 (d10344 v h) (neg2 b329) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b79 : ¬ v 79 := u3x1 h.g16.c1443 (neg2 b295) b20
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b27 : ¬ v 27 := u11x0 (d17184 v h) (neg2 b85) (neg2 b66) (neg2 b2) (neg2 b18) (neg2 b6) (neg2 b52) (neg2 b414) b375 b8 b476
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b373 : v 373 := u13x11 (d16302 v h) (neg2 b299) (neg2 b3) (neg2 b414) (neg2 b52) (neg2 b25) (neg2 b7) b375 b508 (neg2 b477) b507 (neg2 b379) b60
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b25) (neg2 b31)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u6x6 (d10201 v h) (neg2 b293) b20 b576 b578 b575 (neg2 b93)

theorem d17186 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 303 ∨ v 586 ∨ v 614 ∨ v 583 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b300 : ¬ v 300 := u2x0 h.g17.c1477 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b37 : v 37 := u7x0 (d15375 v h) (neg2 b63) (neg2 b299) b614 b586 (neg2 b75) b583
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  exact u4x4 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36) (neg2 b37)

theorem d17187 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 2 ∨ ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b85 : ¬ v 85 := u6x0 (d17185 v h) (neg2 b2) (neg2 b378) b444 b8 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b63 : ¬ v 63 := u7x0 (d17186 v h) b303 b586 b614 b583 b8 b476
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b373 : v 373 := u11x9 (d16266 v h) b10 (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 (neg2 b379) b60
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g1.c159 (neg2 b7) (neg2 b52) (neg2 b53)
  have b542 : ¬ v 542 := u11x1 (d13247 v h) b20 (neg2 b378) (neg2 b293) b476 b475 b443 b575 (neg2 b93) b576 b444
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d17188 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 59 ∨ v 373 ∨ v 449 ∨ v 157 ∨ v 34 ∨ ¬ v 378 ∨ v 323 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b77 : v 77 := u2x0 h.g18.c1659 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b51 : ¬ v 51 := u8x1 (d15804 v h) b323 b389 (neg2 b52) (neg2 b378) (neg2 b377) b393 b59
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52) (neg2 b55)

theorem d17189 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 340 ∨ v 292 ∨ v 291 ∨ v 339 ∨ v 336 ∨ v 288 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 444 ∨ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : v 19 := u9x0 (d6513 v h) (neg2 b61) b444 b443 b575 b20 b475 (neg2 b93) b476
  have b5 : v 5 := u11x9 (d14075 v h) (neg2 b61) b336 b288 b444 b291 b339 b443 b340 b292 (neg2 b84)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d17190 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b18 : v 18 := u5x1 (d10344 v h) (neg2 b329) b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b85 : ¬ v 85 := u6x0 (d17185 v h) (neg2 b2) (neg2 b378) b444 b8 b476
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b10 : v 10 := u6x0 (d17187 v h) (neg2 b2) (neg2 b378) b444 b8 b476
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b61 : ¬ v 61 := u12x0 (d17189 v h) b340 b292 b291 b339 b336 b288 (neg2 b2) (neg2 b18) b444 b20 b476
  have b450 : v 450 := u4x2 (d9742 v h) b61 b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u10x10 (d17188 v h) b61 b59 b373 b449 b157 b34 (neg2 b378) b323 b8 b476

theorem d17191 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ ¬ v 27 ∨ ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b18 : v 18 := u5x1 (d10344 v h) (neg2 b329) b445 b443 b444
  have b2 : ¬ v 2 := u5x0 (d17190 v h) (neg2 b378) b444 b8 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b379 : ¬ v 379 := u11x8 (d16266 v h) b10 (neg2 b52) (neg2 b414) b429 (neg2 b7) b375 b508 b507 b373 b60
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d17192 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b373 : v 373 := u6x0 (d17191 v h) (neg2 b27) (neg2 b378) b444 b8 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17193 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 610 ∨ v 582 ∨ v 27 ∨ ¬ v 378 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b49 : ¬ v 49 := u4x2 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b52)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b61 : ¬ v 61 := u9x5 (d15594 v h) b27 b610 b582 b28 b207 (neg2 b293) b607 b579
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  exact u4x4 (d9742 v h) b61 b449 b450 b17

theorem d17194 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b2 : ¬ v 2 := u5x0 (d17190 v h) (neg2 b378) b444 b8 b476
  have b27 : ¬ v 27 := u5x0 (d17192 v h) (neg2 b378) b444 b8 b476
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b374 : ¬ v 374 := u7x0 (d17193 v h) b610 b582 b27 (neg2 b378) b8 b476
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b33 : ¬ v 33 := u4x0 h.g6.c535 (neg2 b36) (neg2 b49) (neg2 b52)
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d17195 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b378 : ¬ v 378 := u4x0 (d17194 v h) b444 b8 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b612 : v 612 := u12x1 (d12731 v h) b476 (neg2 b62) b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206
  have b85 : ¬ v 85 := u9x8 (d14677 v h) (neg2 b62) b297 b345 b298 b346 b476 b8 b475
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b340 : v 340 := u7x2 (d10082 v h) b43 (neg2 b89) b337 (neg2 b335) b339 b336
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d17196 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17181 v h) b8 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b7 : v 7 := u3x0 (d17183 v h) b8 b476
  have b444 : v 444 := u3x0 (d17195 v h) b8 b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b295 : v 295 := u7x3 (d10032 v h) b8 (neg2 b85) b298 (neg2 b293) b297 b294
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b6 : v 6 := u8x4 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) (neg2 b36) b8 b60
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d17197 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ ¬ v 2 ∨ v 36 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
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
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b540 : v 540 := u11x6 (d12619 v h) b476 b7 b475 b477 (neg2 b509) b345 b373 b346 b342 (neg2 b84)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44)
  have b401 : ¬ v 401 := u2x0 h.g24.c2122 b46
  have b433 : ¬ v 433 := u2x0 h.g25.c2248 b46
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b434 : v 434 := u5x3 (d9917 v h) (neg2 b64) (neg2 b380) b12 b433
  have b18 : ¬ v 18 := u4x2 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b22)
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  exact u5x5 (d10344 v h) (neg2 b329) b18 b445 b443 b444

theorem d17198 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 81 ∨ ¬ v 373 ∨ ¬ v 2 ∨ v 614 ∨ ¬ v 102 ∨ ¬ v 27 ∨ v 477 ∨ v 248 ∨ v 507 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b612 : v 612 := u10x0 (d13273 v h) b81 b614 (neg2 b509) b248 (neg2 b34) (neg2 b2) (neg2 b102) (neg2 b57) b247
  have b508 : v 508 := u13x2 (d15937 v h) b21 (neg2 b299) (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  exact u3x3 (d17060 v h) (neg2 b612) (neg2 b373) (neg2 b508)

theorem d17199 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 414 ∨ v 543 ∨ v 411 ∨ ¬ v 59 ∨ ¬ v 2 ∨ v 542 ∨ v 36 ∨ v 539 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b63 : v 63 := u5x0 (d9984 v h) (neg2 b378) b36 b526 b525
  exact u7x7 (d11698 v h) (neg2 b63) b543 b411 b10 (neg2 b299) b4 (neg2 b85)

theorem d17200 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 36 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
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
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : v 373 := u8x0 (d17197 v h) (neg2 b2) b36 b7 (neg2 b378) (neg2 b20) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b379 : v 379 := u10x1 (d13758 v h) b36 b58 (neg2 b509) b345 b7 (neg2 b102) b70 b476 b475
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b81 : ¬ v 81 := u3x1 h.g20.c1817 (neg2 b343) b36
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b579 : ¬ v 579 := u2x0 h.g35.c3089 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b413 : ¬ v 413 := u13x0 (d17198 v h) b81 (neg2 b373) (neg2 b2) b614 (neg2 b102) (neg2 b27) b477 b248 b507 (neg2 b20) b444 b476
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b26 : v 26 := u5x0 (d10361 v h) (neg2 b329) b477 b476 b475
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b6 : v 6 := u13x0 (d17199 v h) (neg2 b414) b543 b411 (neg2 b59) (neg2 b2) b542 b36 b539 (neg2 b378) (neg2 b20) b444 b476
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b18 : v 18 := u8x6 (d16802 v h) b576 b19 b5 b61 b375 b477 b476
  have b508 : ¬ v 508 := u19x8 (d17064 v h) b444 (neg2 b382) (neg2 b379) b579 b411 (neg2 b102) b248 (neg2 b94) b586 b614 b583 b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  have b580 : v 580 := u9x4 (d5713 v h) b507 (neg2 b94) b579 b475 b476 b63 b28 b29
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d17201 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 36 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : ¬ v 2 := u7x0 (d17200 v h) b36 b7 (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b19 : ¬ v 19 := u5x1 (d13677 v h) (neg2 b94) (neg2 b138) (neg2 b18) (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b576 : v 576 := u7x0 (d17103 v h) b373 b19 b444 b477 b2 b476
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d17202 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b2 : ¬ v 2 := u7x0 (d17200 v h) b36 b7 (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b373 : v 373 := u7x0 (d17201 v h) b36 b7 (neg2 b378) (neg2 b20) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b379 : v 379 := u10x1 (d13758 v h) b36 b58 (neg2 b509) b345 b7 (neg2 b102) b70 b476 b475
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b508 : ¬ v 508 := u19x8 (d17064 v h) b444 (neg2 b382) (neg2 b379) b579 b411 (neg2 b102) b248 (neg2 b94) b586 b614 b583 b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b580 : v 580 := u6x5 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  exact u9x9 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 b10 (neg2 b59)

theorem d17203 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 477 ∨ ¬ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b576 : v 576 := u9x6 (d15606 v h) b17 (neg2 b275) b477 (neg2 b93) b443 b475 b444 b476
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d17204 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 59 ∨ v 477 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d17205 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ ¬ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b374 : ¬ v 374 := u8x0 (d17203 v h) b477 (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b373 : v 373 := u5x4 (d10305 v h) b7 (neg2 b378) b374 b375
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b18 : v 18 := u8x0 (d17204 v h) (neg2 b59) b477 b7 (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u10x0 (d17068 v h) b444 (neg2 b36) b477 (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d17206 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 477 ∨ ¬ v 36 ∨ v 7 ∨ ¬ v 378 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b576 : v 576 := u9x7 (d13238 v h) (neg2 b375) (neg2 b477) b476 b475 b17 b7 (neg2 b93) b444
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d17207 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 477 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b375 : ¬ v 375 := u7x0 (d17206 v h) (neg2 b477) (neg2 b36) b7 (neg2 b378) b444 b476
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : ¬ v 614 := u10x4 (d12280 v h) b21 b576 b444 (neg2 b299) b443 b575 (neg2 b36) (neg2 b20) (neg2 b93)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  exact u5x5 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509) (neg2 b102)

theorem d17208 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 508 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 373 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b3 : v 3 := u9x1 (d12027 v h) (neg2 b299) b571 b443 b444 b445 b137 b10 (neg2 b59)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  exact u3x3 h.g39.c3437 (neg2 b612) (neg2 b59) b33

theorem d17209 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b477 : v 477 := u7x0 (d17205 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b375 : ¬ v 375 := u7x0 (d17206 v h) (neg2 b477) (neg2 b36) b7 (neg2 b378) b444 b476
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b18 : v 18 := u8x0 (d17207 v h) (neg2 b27) (neg2 b477) b7 (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b508 : ¬ v 508 := u9x0 (d17087 v h) (neg2 b36) (neg2 b477) (neg2 b378) (neg2 b20) (neg2 b8) b7 (neg2 b18) b476
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b137 : v 137 := u11x0 (d17208 v h) b508 (neg2 b18) (neg2 b27) (neg2 b373) (neg2 b29) (neg2 b2) (neg2 b36) (neg2 b20) b444 b476
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b414 : v 414 := u6x1 (d13723 v h) b413 (neg2 b378) b7 (neg2 b137) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b102 : ¬ v 102 := u5x4 (d12729 v h) b614 b612 (neg2 b477) (neg2 b509)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  exact u8x8 (d13420 v h) (neg2 b477) (neg2 b311) b443 b444 (neg2 b21) (neg2 b173) (neg2 b29) (neg2 b208)

theorem d17210 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b477 : v 477 := u7x0 (d17205 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b27 : ¬ v 27 := u7x0 (d17209 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b243 : ¬ v 243 := u6x3 (d10353 v h) b445 b443 b444 (neg2 b509) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b375 : ¬ v 375 := u7x0 (d17206 v h) (neg2 b477) (neg2 b36) b7 (neg2 b378) b444 b476
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b413 : v 413 := u8x1 (d16914 v h) b7 (neg2 b378) b444 b394 (neg2 b477) b18 (neg2 b69)
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d17211 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u7x0 (d17205 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b375 : ¬ v 375 := u7x0 (d17206 v h) (neg2 b477) (neg2 b36) b7 (neg2 b378) b444 b476
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b27 : ¬ v 27 := u7x0 (d17209 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b18 : v 18 := u7x0 (d17210 v h) (neg2 b2) b7 (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b434 : v 434 := u5x3 (d9916 v h) b60 (neg2 b380) b12 b433
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : ¬ v 353 := u2x1 h.g25.c2250 (neg2 b434)
  exact u2x2 h.g31.c2694 (neg2 b542) b353

theorem d17212 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 394 ∨ v 386 ∨ ¬ v 18 ∨ v 2 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inl z))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42) (neg2 b44)

theorem d17213 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 59 ∨ v 614 ∨ v 445 ∨ v 571 ∨ ¬ v 102 ∨ v 137 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b3 : v 3 := u9x1 (d12027 v h) (neg2 b299) b571 b443 b444 b445 b137 b10 (neg2 b59)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d17214 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b36 : v 36 := u6x0 (d17202 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b2 : ¬ v 2 := u6x0 (d17211 v h) b7 (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b59 : v 59 := u9x0 (d17212 v h) b394 b386 (neg2 b18) b2 b7 (neg2 b378) (neg2 b20) (neg2 b376)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b21 : ¬ v 21 := u11x0 (d17213 v h) (neg2 b59) b614 b445 b571 (neg2 b102) b137 (neg2 b36) (neg2 b20) b444 b476
  exact u6x6 (d10206 v h) b21 (neg2 b299) b576 b578 b575 (neg2 b93)

theorem d17215 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 72 ∨ v 9 ∨ v 10 ∨ v 374 ∨ v 373 ∨ v 95 ∨ v 252 ∨ ¬ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b81 : ¬ v 81 := u4x0 (d10300 v h) b374 b375 b373
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d17216 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 21 ∨ v 576 ∨ v 373 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : ¬ v 78 := u8x0 (d15123 v h) b6 b10 (neg2 b21) b444 b576 b18 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b375 : v 375 := u10x0 (d17215 v h) (neg2 b72) b9 b10 b374 b373 b95 b252 (neg2 b7) b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b540 : v 540 := u10x1 (d13262 v h) (neg2 b323) b1 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b84)
  have b5 : ¬ v 5 := u8x2 (d15271 v h) (neg2 b414) b477 (neg2 b3) (neg2 b2) b475 b10 b476
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b61 : ¬ v 61 := u3x1 h.g31.c2681 (neg2 b540) b5
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  exact u7x7 (d16902 v h) b61 b6 b421 (neg2 b323) b477 b18 b476

theorem d17217 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 576 ∨ v 373 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b6 : v 6 := u10x0 (d17216 v h) (neg2 b21) b576 b373 b36 (neg2 b2) (neg2 b7) (neg2 b20) b444 b476
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  exact u10x10 (d17215 v h) b375 (neg2 b72) b9 b10 b374 b373 b95 b252 (neg2 b7) b476

theorem d17218 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 373 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u9x0 (d17217 v h) b576 b373 b36 (neg2 b2) (neg2 b7) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d17219 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 373 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b576 : v 576 := u8x0 (d17218 v h) b373 b36 (neg2 b2) (neg2 b7) (neg2 b20) b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b375 : v 375 := u10x0 (d17215 v h) (neg2 b72) b9 b10 b374 b373 b95 b252 (neg2 b7) b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b411 : ¬ v 411 := u4x3 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b63 : ¬ v 63 := u7x0 (d11698 v h) b543 b411 b10 (neg2 b299) b4 (neg2 b85)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b33 : v 33 := u15x13 (d15365 v h) b63 (neg2 b7) (neg2 b8) b477 b526 b518 (neg2 b329) (neg2 b3) (neg2 b323) (neg2 b2) b475 (neg2 b378) (neg2 b376) b476
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d17220 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 36 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b576 : v 576 := u8x0 (d17218 v h) b373 b36 (neg2 b2) (neg2 b7) (neg2 b20) b444 b476
  have b21 : ¬ v 21 := u8x0 (d17219 v h) b373 b36 (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17221 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d5714 v h) (neg2 b378) (neg2 b376) (neg2 b7) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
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
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b373 : v 373 := u7x0 (d17220 v h) b36 (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b275 : ¬ v 275 := u9x1 (d15606 v h) b17 b477 (neg2 b93) b443 b475 b576 b444 b476
  have b323 : ¬ v 323 := u10x0 (d13262 v h) b540 b1 b17 (neg2 b20) (neg2 b7) (neg2 b93) b576 b444 (neg2 b84)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b508 : ¬ v 508 := u15x2 (d16800 v h) b275 b6 b5 (neg2 b8) b346 (neg2 b102) b253 b345 b614 b61 b323 (neg2 b341) b18 (neg2 b69)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b21 : v 21 := u13x0 (d15937 v h) (neg2 b299) b508 (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u9x9 (d12043 v h) (neg2 b299) b9 (neg2 b64) b12 b10 b540 b539 (neg2 b84) b411

theorem d17222 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 576 ∨ v 243 ∨ v 34 ∨ ¬ v 36 ∨ v 4 ∨ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b300 : ¬ v 300 := u3x0 h.g17.c1482 (neg2 b75) b37
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b301 : v 301 := u7x3 (d10037 v h) b10 (neg2 b85) (neg2 b299) b300 b303 b304
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  exact u2x2 h.g24.c2164 (neg2 b411) (neg2 b82)

theorem d17223 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 477 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b36 : v 36 := u6x0 (d17221 v h) (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u5x0 (d5714 v h) (neg2 b378) (neg2 b376) (neg2 b7) (neg2 b2)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u11x0 (d17222 v h) b576 b243 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b508 : v 508 := u13x2 (d15937 v h) b21 (neg2 b299) (neg2 b27) b477 (neg2 b93) b507 b443 b475 b575 b576 b444 b476
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b61 : ¬ v 61 := u9x4 (d16876 v h) (neg2 b508) (neg2 b378) (neg2 b8) (neg2 b36) b477 (neg2 b20) b18 b476
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b5 : v 5 := u10x1 (d16821 v h) (neg2 b508) (neg2 b8) (neg2 b36) b61 b390 b477 (neg2 b20) b18 b476
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d17224 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 65 ∨ v 243 ∨ v 373 ∨ v 34 ∨ ¬ v 36 ∨ v 4 ∨ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b158 : v 158 := u16x1 (d14243 v h) b34 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b375 : v 375 := u10x0 (d17215 v h) (neg2 b72) b9 b10 b374 b373 b95 b252 (neg2 b7) b476
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u7x7 (d12609 v h) (neg2 b323) b444 b1 b5 b17 b540 (neg2 b84)

theorem d17225 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 373 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b36 : v 36 := u6x0 (d17221 v h) (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b576 : v 576 := u7x0 (d17223 v h) b477 (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : ¬ v 21 := u12x0 (d17224 v h) (neg2 b65) b243 b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17226 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 576 ∨ ¬ v 477 ∨ v 373 ∨ v 34 ∨ ¬ v 36 ∨ v 4 ∨ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b75 : v 75 := u3x0 (d8150 v h) b374 b375
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b29 : v 29 := u3x2 h.g28.c2438 (neg2 b477) (neg2 b299)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b243 : v 243 := u11x2 (d17222 v h) (neg2 b21) b576 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b300 : ¬ v 300 := u3x0 h.g17.c1482 (neg2 b75) b37
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b95 : v 95 := u10x6 (d17215 v h) b375 (neg2 b72) b9 b10 b374 b373 b252 (neg2 b7) b476
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b304 : v 304 := u7x6 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b99 : ¬ v 99 := u3x1 h.g17.c1508 (neg2 b304) b10
  exact u14x14 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148

theorem d17227 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 477 ∨ v 373 ∨ v 34 ∨ ¬ v 36 ∨ v 4 ∨ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b323 : ¬ v 323 := u7x1 (d15617 v h) b17 (neg2 b477) (neg2 b93) b575 b576 b444
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b75 : v 75 := u3x0 (d8150 v h) b374 b375
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b21 : ¬ v 21 := u12x0 (d17226 v h) b576 (neg2 b477) b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b123 : v 123 := u12x5 (d16946 v h) b413 b414 b243 (neg2 b7) (neg2 b8) (neg2 b36) (neg2 b75) (neg2 b73) (neg2 b20) b18 (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  exact u2x2 h.g8.c694 (neg2 b123) b39

theorem d17228 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 576 ∨ ¬ v 477 ∨ v 413 ∨ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b445 : v 445 := u6x0 (d10353 v h) b443 b444 (neg2 b243) (neg2 b509) (neg2 b173)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b5 : ¬ v 5 := u4x2 (d13871 v h) (neg2 b95) (neg2 b7) (neg2 b173)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b27 : v 27 := u3x2 h.g28.c2437 (neg2 b477) (neg2 b287)
  have b323 : v 323 := u7x3 (d16920 v h) b5 b413 b61 (neg2 b477) b18 (neg2 b69)
  exact u10x10 (d16978 v h) b61 (neg2 b7) b5 (neg2 b8) (neg2 b27) (neg2 b323) (neg2 b477) (neg2 b20) b18 (neg2 b69)

theorem d17229 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b36 : v 36 := u6x0 (d17221 v h) (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b477 : v 477 := u7x0 (d17225 v h) b373 (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b576 : v 576 := u11x0 (d17227 v h) (neg2 b477) b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b243 : ¬ v 243 := u9x0 (d17228 v h) (neg2 b576) (neg2 b477) b413 b18 (neg2 b7) (neg2 b20) b444 b476
  have b21 : ¬ v 21 := u12x0 (d17224 v h) (neg2 b65) b243 b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17230 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b36 : v 36 := u6x0 (d17221 v h) (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b373 : v 373 := u6x0 (d17229 v h) (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b477 : v 477 := u7x1 (d17223 v h) b576 (neg2 b2) (neg2 b378) (neg2 b20) b444 b476
  have b329 : ¬ v 329 := u8x0 (d15455 v h) (neg2 b93) b576 (neg2 b477) b443 b575 b444 b18
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d17231 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 373 ∨ v 579 ∨ ¬ v 26 ∨ v 477 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b375 : v 375 := u11x1 (d12636 v h) (neg2 b21) b579 b582 (neg2 b7) (neg2 b299) (neg2 b26) (neg2 b94) b373 (neg2 b20) (neg2 b18)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d17232 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : ¬ v 2 := u5x0 (d17230 v h) (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b576 : v 576 := u7x0 (d17103 v h) b373 b19 b444 b477 b2 b476
  have b21 : ¬ v 21 := u11x0 (d17231 v h) b373 b579 (neg2 b26) b477 (neg2 b94) (neg2 b6) (neg2 b18) (neg2 b7) (neg2 b20) b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b525 : v 525 := u5x4 (d9984 v h) b63 (neg2 b378) b36 b526
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  exact u2x2 h.g23.c2078 (neg2 b385) b42

theorem d17233 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u5x0 (d17230 v h) (neg2 b378) (neg2 b20) b444 b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : v 59 := u6x0 (d17232 v h) b36 (neg2 b378) (neg2 b20) b444 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b373 : v 373 := u7x1 (d17103 v h) b576 b19 b444 b477 b2 b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b580 : v 580 := u6x5 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b25 : v 25 := u3x2 h.g35.c3099 (neg2 b580) (neg2 b59)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b445 : v 445 := u9x5 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b137 b10 (neg2 b59)
  exact u3x3 (d10449 v h) (neg2 b414) (neg2 b138) (neg2 b445)

theorem d17234 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : ¬ v 2 := u5x0 (d17230 v h) (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : v 59 := u6x0 (d17232 v h) b36 (neg2 b378) (neg2 b20) b444 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b21 : ¬ v 21 := u6x0 (d17233 v h) b36 (neg2 b378) (neg2 b20) b444 b476
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d17235 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : ¬ v 2 := u5x0 (d17230 v h) (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b36 : v 36 := u5x0 (d17234 v h) (neg2 b378) (neg2 b20) b444 b476
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b7 : v 7 := u5x0 (d17214 v h) (neg2 b378) (neg2 b20) b444 b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b576 : v 576 := u6x1 (d12004 v h) (neg2 b275) b444 b17 b19 (neg2 b93)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b540 : v 540 := u6x2 (d14358 v h) (neg2 b275) b1 b2 b3 (neg2 b69)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b13 : v 13 := u3x2 h.g31.c2684 (neg2 b540) (neg2 b65)
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d17236 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u5x0 (d17230 v h) (neg2 b378) (neg2 b20) b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b36 : v 36 := u5x0 (d17234 v h) (neg2 b378) (neg2 b20) b444 b476
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b59 : v 59 := u5x0 (d17235 v h) (neg2 b378) (neg2 b20) b444 b476
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b21 : ¬ v 21 := u11x0 (d17213 v h) (neg2 b59) b614 b445 b571 (neg2 b102) b137 (neg2 b36) (neg2 b20) b444 b476
  exact u6x6 (d10206 v h) b21 (neg2 b299) b576 b578 b575 (neg2 b93)

theorem d17237 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 373 ∨ v 375 ∨ v 374 ∨ v 252 ∨ ¬ v 7 ∨ v 95 ∨ ¬ v 72 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u10x10 (d17215 v h) b375 (neg2 b72) b9 b10 b374 b373 b95 b252 (neg2 b7) b476

theorem d17238 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 36 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b445 : ¬ v 445 := u5x0 (d8210 v h) (neg2 b40) (neg2 b317) (neg2 b37) (neg2 b299)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u5x0 (d12546 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b7 : v 7 := u4x2 (d17093 v h) b36 (neg2 b62) b476
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u5x1 (d10307 v h) (neg2 b376) b374 b375 b373
  have b576 : v 576 := u8x0 (d17218 v h) b373 b36 (neg2 b2) (neg2 b7) (neg2 b20) b444 b476
  have b21 : ¬ v 21 := u10x0 (d17237 v h) b373 b375 b374 b252 (neg2 b7) b95 (neg2 b72) (neg2 b20) b476
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b10 : v 10 := u10x3 (d15018 v h) b81 b253 (neg2 b8) b21 (neg2 b20) (neg2 b62) b257 b252 b258
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u5x5 (d10590 v h) b9 b375 b373 (neg2 b299) (neg2 b379)

theorem d17239 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b7 : v 7 := u4x2 (d17093 v h) b36 (neg2 b62) b476
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b88 : ¬ v 88 := u7x1 (d10090 v h) b36 b342 b343 (neg2 b341) b345 b346
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b373 : v 373 := u5x0 (d17238 v h) b36 (neg2 b20) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b24 : v 24 := u7x0 (d17063 v h) (neg2 b317) b576 b444 (neg2 b27) b477 b476
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u11x11 (d14764 v h) b81 b248 b253 (neg2 b7) (neg2 b8) b249 b254 (neg2 b72) (neg2 b57) b252 b247

theorem d17240 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 36 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 20 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : ¬ v 341 := u7x0 (d17095 v h) b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b208 : ¬ v 208 := u7x0 (d17096 v h) b58 (neg2 b62) (neg2 b20) (neg2 b8) b7 b476
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b297 : v 297 := u7x5 (d10030 v h) b7 (neg2 b84) b298 b295 (neg2 b293) b294
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b91 : ¬ v 91 := u3x1 h.g16.c1455 (neg2 b297) b7
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b33 : v 33 := u8x1 (d16960 v h) b98 b123 b58 (neg2 b62) (neg2 b36) (neg2 b20) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d17241 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 2 ∨ v 373 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b36 : v 36 := u4x0 (d17239 v h) (neg2 b20) b444 b476
  have b7 : v 7 := u6x0 (d17240 v h) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b360 : ¬ v 360 := u2x0 h.g22.c1936 (neg2 b62)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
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
  have b477 : ¬ v 477 := u11x1 (d17227 v h) b576 b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b208 : v 208 := u7x4 (d10375 v h) b477 b476 b475 (neg2 b509) b207 b206
  have b243 : ¬ v 243 := u6x3 (d10368 v h) b477 b476 b475 (neg2 b509) (neg2 b208)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b21 : ¬ v 21 := u11x0 (d17222 v h) b576 b243 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b14 : ¬ v 14 := u4x1 h.g2.c189 (neg2 b8) (neg2 b20) (neg2 b23)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  exact u6x6 (d10107 v h) b14 (neg2 b85) b364 (neg2 b359) b361 b360

theorem d17242 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 576 ∨ v 413 ∨ v 18 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b36 : v 36 := u4x0 (d17239 v h) (neg2 b20) b444 b476
  have b7 : v 7 := u6x0 (d17240 v h) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b477 : ¬ v 477 := u9x2 (d17228 v h) (neg2 b243) (neg2 b576) b413 b18 (neg2 b7) (neg2 b20) b444 b476
  exact u6x6 (d10368 v h) b477 b476 b475 (neg2 b243) (neg2 b509) (neg2 b208)

theorem d17243 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 373 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b36 : v 36 := u4x0 (d17239 v h) (neg2 b20) b444 b476
  have b7 : v 7 := u6x0 (d17240 v h) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b576 : v 576 := u6x0 (d17241 v h) (neg2 b2) b373 (neg2 b20) b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b243 : ¬ v 243 := u7x0 (d17242 v h) (neg2 b576) b413 b18 (neg2 b20) b444 b476
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b21 : ¬ v 21 := u12x0 (d17224 v h) (neg2 b65) b243 b373 b34 (neg2 b36) b4 b18 (neg2 b7) (neg2 b20) b444 b476
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17244 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b36 : v 36 := u4x0 (d17239 v h) (neg2 b20) b444 b476
  have b7 : v 7 := u6x0 (d17240 v h) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d17245 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b378 : ¬ v 378 := u4x0 (d17236 v h) (neg2 b20) b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b36 : v 36 := u4x0 (d17239 v h) (neg2 b20) b444 b476
  have b7 : v 7 := u6x0 (d17240 v h) (neg2 b36) b58 (neg2 b62) (neg2 b20) b476
  have b138 : ¬ v 138 := u4x0 (d17244 v h) (neg2 b20) b444 b476
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b373 : v 373 := u5x1 (d17243 v h) (neg2 b2) (neg2 b20) b444 b476
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d17246 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b393 : ¬ v 393 := u6x0 (d9498 v h) b20 b17 b476 b475 b444
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b373 : v 373 := u5x1 (d16945 v h) b7 (neg2 b378) b375 (neg2 b293)
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b542 : ¬ v 542 := u11x1 (d13247 v h) b20 (neg2 b378) (neg2 b293) b476 b475 b443 b575 (neg2 b93) b576 b444
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b540 : v 540 := u6x3 (d10128 v h) b7 (neg2 b293) b542 b539 (neg2 b84)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d17247 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 66 ∨ ¬ v 378 ∨ v 413 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b82 : ¬ v 82 := u6x2 (d12721 v h) b414 b373 b413 (neg2 b137) (neg2 b69)
  have b79 : ¬ v 79 := u4x0 (d10299 v h) b374 b375 b373
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b6 : v 6 := u7x5 (d14743 v h) (neg2 b411) (neg2 b8) (neg2 b378) b192 b20 (neg2 b69)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d17248 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 378 ∨ ¬ v 2 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b614 : ¬ v 614 := u10x3 (d12786 v h) b576 b444 (neg2 b378) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b18 : v 18 := u7x0 (d17247 v h) (neg2 b66) (neg2 b378) b413 b373 b444 b476
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b79 : v 79 := u6x0 (d9832 v h) (neg2 b57) b179 b177 b5 b178
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b14 : v 14 := u5x3 (d9920 v h) b60 (neg2 b381) b438 b437
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17249 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 73 ∨ ¬ v 378 ∨ v 281 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b66 : ¬ v 66 := u7x1 (d17247 v h) b18 (neg2 b378) b413 b373 b444 b476
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d17250 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 378 ∨ ¬ v 2 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b576 : v 576 := u6x0 (d17248 v h) (neg2 b378) (neg2 b2) b373 b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b18 : v 18 := u7x0 (d17249 v h) (neg2 b73) (neg2 b378) b281 b373 b444 b476
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b341 : ¬ v 341 := u5x0 (d10346 v h) b20 b445 b443 b444
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b379 : ¬ v 379 := u5x4 (d10590 v h) b9 b375 b373 (neg2 b299)
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b89 : v 89 := u6x0 (d10028 v h) b298 b295 (neg2 b293) b297 b294
  have b303 : v 303 := u7x5 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b304
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b559 : ¬ v 559 := u3x0 h.g33.c2878 (neg2 b378) b44
  have b587 : ¬ v 587 := u3x0 h.g36.c3175 (neg2 b378) b44
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b353 : v 353 := u4x0 (d10167 v h) (neg2 b89) b559 b560
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  have b46 : ¬ v 46 := u4x3 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b42)
  exact u5x5 (d10228 v h) b46 (neg2 b353) (neg2 b96) b587 b588

theorem d17251 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 2 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b576 : v 576 := u6x0 (d17248 v h) (neg2 b378) (neg2 b2) b373 b444 b476
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b21 : ¬ v 21 := u6x0 (d17250 v h) (neg2 b378) (neg2 b2) b373 b444 b476
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b612 : v 612 := u9x1 (d13822 v h) b508 b347 b37 b34 (neg2 b102) b411 b507 b60
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d17252 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 79 ∨ ¬ v 29 ∨ v 189 ∨ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d17253 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b508 : ¬ v 508 := u6x1 (d13048 v h) b208 b476 b207 (neg2 b173) b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u5x0 (d17251 v h) (neg2 b2) b373 b444 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b19 : v 19 := u8x5 (d9531 v h) b20 (neg2 b93) b575 b476 b475 (neg2 b62) b443
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b21 : ¬ v 21 := u8x0 (d17252 v h) (neg2 b23) (neg2 b19) (neg2 b74) b79 (neg2 b29) b189 b187
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b9 : v 9 := u7x0 (d10036 v h) (neg2 b84) (neg2 b299) b301 b300 b303 b304
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b18 : v 18 := u9x7 (d15140 v h) b508 b10 b21 b304 b352 b576 b507 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b6 : v 6 := u10x0 (d17143 v h) (neg2 b19) (neg2 b72) (neg2 b57) b79 (neg2 b8) b100 (neg2 b7) (neg2 b18) (neg2 b69)
  exact u14x14 (d14085 v h) b20 b343 b342 b295 b294 (neg2 b75) (neg2 b57) b79 b475 (neg2 b8) b476 b5 (neg2 b6) (neg2 b69)

theorem d17254 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : ¬ v 2 := u4x0 (d17253 v h) b373 b444 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b25 : v 25 := u3x2 h.g28.c2435 (neg2 b477) (neg2 b275)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b612 : v 612 := u5x1 (d12729 v h) b614 (neg2 b477) (neg2 b509) (neg2 b102)
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b53 : ¬ v 53 := u4x3 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b49)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d17255 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b373 : v 373 := u3x0 (d17254 v h) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b578 : v 578 := u6x3 (d10201 v h) (neg2 b293) b20 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b19 : v 19 := u9x8 (d5984 v h) b20 b475 (neg2 b93) b576 b444 b476 b443 b575
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b542 : ¬ v 542 := u5x0 (d9176 v h) (neg2 b359) (neg2 b23) (neg2 b19) (neg2 b335)
  have b7 : v 7 := u3x0 (d17246 v h) b444 b476
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b10 : v 10 := u9x7 (d12027 v h) (neg2 b299) b3 b571 b443 b444 b445 b137 (neg2 b59)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  exact u6x6 (d10133 v h) b9 (neg2 b299) b542 b540 b539 (neg2 b84)

theorem d17256 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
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
  have b20 : ¬ v 20 := u3x0 (d17245 v h) b444 b476
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b373 : v 373 := u3x0 (d17254 v h) b444 b476
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b33 : ¬ v 33 := u3x0 (d17255 v h) b444 b476
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b62 : ¬ v 62 := u12x2 (d12731 v h) b476 b612 b475 b443 b575 (neg2 b509) b207 b20 (neg2 b93) (neg2 b102) b206
  have b614 : v 614 := u5x0 (d12729 v h) b612 (neg2 b477) (neg2 b509) (neg2 b102)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  exact u10x10 (d12786 v h) b576 b444 (neg2 b378) (neg2 b614) (neg2 b293) b476 (neg2 b509) b475 b20 (neg2 b93)

theorem d17257 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b343 : v 343 := u7x3 (d10086 v h) b7 (neg2 b84) b342 (neg2 b341) b345 b346
  have b540 : v 540 := u11x6 (d12619 v h) b476 b7 b475 b477 (neg2 b509) b345 b373 b346 b342 (neg2 b84)
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : ¬ v 3 := u5x4 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d17258 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u3x3 (d10443 v h) (neg2 b69) b137 b138

theorem d17259 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b36 : v 36 := u4x0 (d17257 v h) (neg2 b378) b7 b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b35 : v 35 := u7x0 (d15587 v h) b614 b586 (neg2 b509) (neg2 b61) (neg2 b477) b583
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b540 : v 540 := u8x2 (d16987 v h) (neg2 b378) b373 b7 b413 (neg2 b293) (neg2 b137) b476
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d17260 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b378 : ¬ v 378 := u3x0 (d17259 v h) b7 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b36 : v 36 := u4x0 (d17093 v h) (neg2 b62) b7 b476
  exact u6x6 (d17240 v h) b7 (neg2 b36) b58 (neg2 b62) (neg2 b20) b476

theorem d17261 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 375 ∨ v 252 ∨ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b374 : v 374 := u10x3 (d17237 v h) (neg2 b21) b373 b375 b252 (neg2 b7) b95 (neg2 b72) (neg2 b20) b476
  exact u3x3 h.g23.c2060 (neg2 b374) (neg2 b299) b9

theorem d17262 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 576 ∨ v 18 ∨ v 507 ∨ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : ¬ v 21 := u5x0 (d17261 v h) b375 b252 b36 b476
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17263 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 2 ∨ v 507 ∨ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b375 : v 375 := u6x0 (d17262 v h) b576 b18 b507 b36 b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b21 : v 21 := u6x0 (d10206 v h) (neg2 b299) b576 b578 b575 (neg2 b93)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d17264 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 507 ∨ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b576 : v 576 := u5x0 (d17263 v h) (neg2 b2) b507 b36 b476
  have b508 : ¬ v 508 := u3x1 (d15334 v h) (neg2 b576) (neg2 b444)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c182 (neg2 b8) (neg2 b19) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  exact u13x13 (d16933 v h) b6 b79 b508 b4 (neg2 b8) (neg2 b7) b5 b507 b95 (neg2 b61) (neg2 b20) (neg2 b137) (neg2 b69)

theorem d17265 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 378 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b2 : ¬ v 2 := u4x0 (d17264 v h) b507 b36 b476
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b21 : ¬ v 21 := u11x0 (d17231 v h) b373 b579 (neg2 b26) b477 (neg2 b94) (neg2 b6) (neg2 b18) (neg2 b7) (neg2 b20) b476
  have b329 : ¬ v 329 := u6x0 (d13692 v h) b59 b1 b2 b540 (neg2 b69)
  have b9 : v 9 := u8x1 (d13683 v h) (neg2 b299) b1 b540 b373 b2 b539 (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d17268 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : ¬ v 78 := u4x0 (d10298 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b95 : v 95 := u10x6 (d17237 v h) (neg2 b21) b373 b375 b374 b252 (neg2 b7) (neg2 b72) (neg2 b20) b476
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b5 : ¬ v 5 := u4x2 (d13871 v h) (neg2 b95) (neg2 b7) (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b100 : v 100 := u7x4 (d17141 v h) b5 (neg2 b444) (neg2 b8) (neg2 b36) (neg2 b7) (neg2 b69)
  have b304 : v 304 := u7x6 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b99 : ¬ v 99 := u3x1 h.g17.c1508 (neg2 b304) b10
  have b159 : v 159 := u11x1 (d14007 v h) b78 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  exact u2x2 h.g9.c833 (neg2 b159) b99

theorem d17269 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b375 : v 375 := u6x0 (d17268 v h) (neg2 b21) (neg2 b2) (neg2 b20) (neg2 b36) b476
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  exact u3x3 h.g31.c2681 (neg2 b540) (neg2 b61) b5

theorem d17270 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 20 ∨ ¬ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b21 : ¬ v 21 := u5x0 (d17269 v h) (neg2 b2) (neg2 b20) (neg2 b36) b476
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b5 : v 5 := u7x0 (d17141 v h) (neg2 b444) (neg2 b8) (neg2 b36) b100 (neg2 b7) (neg2 b69)
  have b576 : ¬ v 576 := u7x0 (d16116 v h) b184 b182 (neg2 b444) (neg2 b20) b79 (neg2 b8)
  exact u11x11 (d13854 v h) (neg2 b36) b59 b576 (neg2 b444) (neg2 b7) b21 b33 b18 (neg2 b20) (neg2 b5) (neg2 b69)

theorem d17271 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 33 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr z))
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b1 : ¬ v 1 := u4x0 h.g0.c3 (neg2 b7) (neg2 b3) (neg2 b8)
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  exact u7x7 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327 (neg2 b323)

theorem d17272 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u2x0 (d17260 v h) b476
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b8 : v 8 := u2x0 (d17196 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b2 : v 2 := u3x0 (d17271 v h) b33 b476
  have b20 : ¬ v 20 := u4x1 (d17270 v h) (neg2 b2) (neg2 b36) b476
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b5 : v 5 := u7x0 (d17141 v h) (neg2 b444) (neg2 b8) (neg2 b36) b100 (neg2 b7) (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d17273 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr z)
  have b36 : ¬ v 36 := u2x0 (d17272 v h) b476
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b378 : ¬ v 378 := u3x1 (d17265 v h) b36 b476
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b507 : v 507 := u4x1 (d17264 v h) (neg2 b2) b36 b476
  have b34 : ¬ v 34 := u10x5 (d13273 v h) b612 b81 b614 (neg2 b509) b248 (neg2 b2) (neg2 b102) (neg2 b57) b247
  exact u3x3 h.g29.c2545 (neg2 b507) (neg2 b376) b34

theorem d17274 (v : Nat → Prop) (h : Inputs v) : v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected z
  have b69 : v 69 := u2x0 (d16795 v h) b476
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b475 : ¬ v 475 := u3x0 (d13978 v h) b443 (neg2 b69)
  have b509 : v 509 := u2x0 (d17144 v h) b476
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b444 : v 444 := u2x0 (d17256 v h) b476
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b3 : v 3 := u2x0 (d17258 v h) b476
  have b36 : ¬ v 36 := u2x0 (d17272 v h) b476
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b378 : ¬ v 378 := u3x1 (d17265 v h) b36 b476
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b374 : ¬ v 374 := u5x0 (d12546 v h) (neg2 b40) (neg2 b37) (neg2 b317) (neg2 b299)
  have b2 : ¬ v 2 := u2x0 (d17273 v h) b476
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u4x4 (d10446 v h) b25 (neg2 b323) b477 b476

theorem d17275 (v : Nat → Prop) (h : Inputs v) : v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected z
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u2x2 h.g27.c2425 (neg2 b476) b62

theorem d17276 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected z)
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u2x2 h.g27.c2426 (neg2 b476) (neg2 b80)

theorem d17277 (v : Nat → Prop) (h : Inputs v) : v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g14.c1283 b76 (neg2 b62)

theorem d17278 (v : Nat → Prop) (h : Inputs v) : v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g7.c593 b57 (neg2 b62)

theorem d17279 (v : Nat → Prop) (h : Inputs v) : v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g8.c731 b72 (neg2 b62)

theorem d17280 (v : Nat → Prop) (h : Inputs v) : v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g10.c869 b73 (neg2 b62)

theorem d17281 (v : Nat → Prop) (h : Inputs v) : v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g11.c1007 b74 (neg2 b62)

theorem d17282 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : v 206 := Classical.byContradiction (fun z => rejected z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g11.c1029 (neg2 b206) (neg2 b62)

theorem d17283 (v : Nat → Prop) (h : Inputs v) : v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g13.c1145 b75 (neg2 b62)

theorem d17284 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g14.c1293 (neg2 b276) (neg2 b62)

theorem d17285 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 := by
  apply Classical.byContradiction
  intro rejected
  have b282 : v 282 := Classical.byContradiction (fun z => rejected z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g15.c1338 (neg2 b282) (neg2 b62)

theorem d17286 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b288 : v 288 := Classical.byContradiction (fun z => rejected z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g16.c1383 (neg2 b288) (neg2 b62)

theorem d17287 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b294 : v 294 := Classical.byContradiction (fun z => rejected z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u2x2 h.g16.c1428 (neg2 b294) (neg2 b62)

end Cached8101.AsymSevenEight
